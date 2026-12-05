module

public import PaperLib.Analysis.PlanarElasticScattering.KupradzeTensor
public import PaperLib.NumericalAnalysis.BoundaryElement.PlanarKernel

import PaperLib.Analysis.PlanarElasticScattering.AnalyticRegularity.Helmholtz
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral

/-!
# Two-Dimensional Helmholtz Boundary Integral Kernels and Colton--Kress Splitting

Reusable infrastructure for 2D Helmholtz BEM ($\Delta u + k^2 u = 0$ on `EuclideanSpace ℝ (Fin 2)`):
outgoing single/double-layer kernels (`helmholtzSingleKernel`, `helmholtzDoubleKernel`), globally
real-analytic even Bessel cofactors and Colton--Kress logarithmic splittings, off-curve $C^\infty$
regularity and PDEs for layer potentials, and concrete off-diagonal and `unitCircleCurve` witnesses.

## Main declarations

* `BoundaryElement.helmholtzSingleKernel`, `BoundaryElement.helmholtzDoubleKernel`,
  `BoundaryElement.helmholtzSingleKernel_eq_helmholtzFundSol`,
  `BoundaryElement.helmholtzDoubleKernel_eq_fderiv_right`,
  `BoundaryElement.laplacian_helmholtzSingleKernel_add_sq_eq_zero`,
  `BoundaryElement.laplacian_helmholtzDoubleKernel_add_sq_eq_zero`.
* `BoundaryElement.besselJZeroSq`, `BoundaryElement.besselJOneDivSq`,
  `BoundaryElement.besselYZeroSeriesSq`, `BoundaryElement.besselYOneDivSq`,
  `BoundaryElement.analyticOnNhd_besselJZeroSq`, `BoundaryElement.analyticOnNhd_besselJOneDivSq`,
  `BoundaryElement.analyticOnNhd_besselYZeroSeriesSq`,
  `BoundaryElement.analyticOnNhd_besselYOneDivSq`.
* `BoundaryElement.helmholtzSingleLogFactor`, `BoundaryElement.helmholtzSingleSmoothPart`,
  `BoundaryElement.helmholtzDoubleLogFactor`, `BoundaryElement.helmholtzDoubleSmoothPart`,
  `BoundaryElement.helmholtzSingleKernel_eq_coltonKress`,
  `BoundaryElement.helmholtzDoubleKernel_eq_coltonKress`,
  `BoundaryElement.analyticOnNhd_helmholtzSingleLogFactor`,
  `BoundaryElement.analyticOnNhd_helmholtzSingleSmoothPart`,
  `BoundaryElement.analyticOnNhd_helmholtzDoubleLogFactor`,
  `BoundaryElement.analyticOnNhd_helmholtzDoubleSmoothPart`.
* `BoundaryElement.helmholtzSingleLayerPotential`, `BoundaryElement.helmholtzDoubleLayerPotential`,
  `BoundaryElement.contDiffOn_helmholtzSingleLayerPotential`,
  `BoundaryElement.laplacian_helmholtzSingleLayerPotential_add_sq_eq_zero`,
  `BoundaryElement.contDiffOn_helmholtzDoubleLayerPotential`,
  `BoundaryElement.laplacian_helmholtzDoubleLayerPotential_add_sq_eq_zero`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff RealInnerProductSpace

namespace BoundaryElement

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Outgoing Helmholtz Single- and Double-Layer Kernels -/

section HelmholtzKernels

/-- 2D outgoing Helmholtz single-layer kernel $G_k(x, y) = \frac{i}{4} H_0^{(1)}(k \|x - y\|)$. -/
def helmholtzSingleKernel (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (Complex.I / 4) * Complex.hankelH1Int 0 (k * ‖x - y‖)

theorem helmholtzSingleKernel_def (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    helmholtzSingleKernel k x y = (Complex.I / 4) * Complex.hankelH1Int 0 (k * ‖x - y‖) := rfl

@[simp, grind =] theorem helmholtzSingleKernel_apply (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    helmholtzSingleKernel k x y = (Complex.I / 4) * Complex.hankelH1Int 0 (k * ‖x - y‖) := rfl

theorem helmholtzSingleKernel_eq_helmholtzFundSol (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    helmholtzSingleKernel k x y = Elasticity.helmholtzFundSol k x y := by
  rw [helmholtzSingleKernel_def, Elasticity.helmholtzFundSol_def]

theorem helmholtzSingleKernel_comm (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    helmholtzSingleKernel k x y = helmholtzSingleKernel k y x := by
  simp only [helmholtzSingleKernel_def, norm_sub_rev]

theorem helmholtzSingleKernel_self (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzSingleKernel k x x = Complex.I / 4 := by simp [Complex.hankelH1Int_def]

theorem helmholtzSingleKernel_ne_zero {k : ℝ} (hk : 0 < k)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) : helmholtzSingleKernel k x y ≠ 0 := by
  rw [helmholtzSingleKernel_eq_helmholtzFundSol]; exact Elasticity.helmholtzFundSol_ne_zero hk hxy

theorem contDiffAt_helmholtzSingleKernel_left {k : ℝ} (hk : 0 < k)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    ContDiffAt ℝ ∞ (fun z ↦ helmholtzSingleKernel k z y) x := by
  simp_rw [helmholtzSingleKernel_eq_helmholtzFundSol]
  exact Elasticity.contDiffAt_helmholtzFundSol_left hk hxy

theorem contDiffAt_helmholtzSingleKernel_right {k : ℝ} (hk : 0 < k)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    ContDiffAt ℝ ∞ (fun z ↦ helmholtzSingleKernel k x z) y := by
  simp_rw [helmholtzSingleKernel_eq_helmholtzFundSol]
  exact Elasticity.contDiffAt_helmholtzFundSol_right hk hxy

theorem contDiffOn_helmholtzSingleKernel {k : ℝ} (hk : 0 < k) :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      helmholtzSingleKernel k p.1 p.2) {p | p.1 ≠ p.2} := by
  intro p hp; have hsub : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hp
  have hnorm : ContDiffAt ℝ ∞ (fun q : E₂ × E₂ ↦ k * ‖q.1 - q.2‖) p :=
    contDiffAt_const.mul ((contDiffAt_norm ℝ hsub).comp p (contDiffAt_fst.sub contDiffAt_snd))
  exact (contDiffAt_const.mul ((Complex.contDiffAt_hankelH1Int 0
    (mul_pos hk (norm_pos_iff.mpr hsub))).comp p hnorm)).contDiffWithinAt

theorem laplacian_helmholtzSingleKernel_add_sq_eq_zero {k : ℝ} (hk : 0 < k)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    Δ (fun z ↦ helmholtzSingleKernel k z y) x + (k : ℂ) ^ 2 * helmholtzSingleKernel k x y = 0 := by
  rw [Elasticity.laplacian_eq_planarScalarLaplacian
    ((contDiffAt_helmholtzSingleKernel_left hk hxy).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞))]
  simp_rw [helmholtzSingleKernel_eq_helmholtzFundSol]
  exact Elasticity.planarScalarLaplacian_helmholtzFundSol_add_sq_eq_zero hk hxy

/-- 2D outgoing Helmholtz double-layer kernel
$K_k(x, y; \nu_y) = \frac{i k}{4} \frac{\langle x - y, \nu_y \rangle}{\|x - y\|}
H_1^{(1)}(k \|x - y\|)$. -/
def helmholtzDoubleKernel (k : ℝ) (x y νy : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (Complex.I * (k : ℂ) / 4) * ((inner ℝ (x - y) νy : ℂ) / (‖x - y‖ : ℂ)) *
    Complex.hankelH1Int 1 (k * ‖x - y‖)

theorem helmholtzDoubleKernel_def (k : ℝ) (x y νy : EuclideanSpace ℝ (Fin 2)) :
    helmholtzDoubleKernel k x y νy = (Complex.I * (k : ℂ) / 4) *
      ((inner ℝ (x - y) νy : ℂ) / (‖x - y‖ : ℂ)) * Complex.hankelH1Int 1 (k * ‖x - y‖) := rfl

@[simp, grind =] theorem helmholtzDoubleKernel_apply (k : ℝ)
    (x y νy : EuclideanSpace ℝ (Fin 2)) : helmholtzDoubleKernel k x y νy =
      (Complex.I * (k : ℂ) / 4) * ((inner ℝ (x - y) νy : ℂ) / (‖x - y‖ : ℂ)) *
        Complex.hankelH1Int 1 (k * ‖x - y‖) := rfl

theorem helmholtzDoubleKernel_self (k : ℝ) (x νy : EuclideanSpace ℝ (Fin 2)) :
    helmholtzDoubleKernel k x x νy = 0 := by simp

theorem helmholtzDoubleKernel_neg_right (k : ℝ) (x y νy : EuclideanSpace ℝ (Fin 2)) :
    helmholtzDoubleKernel k x y (-νy) = -helmholtzDoubleKernel k x y νy := by
  simp only [helmholtzDoubleKernel_def, inner_neg_right, Complex.ofReal_neg, neg_div, mul_neg,
    neg_mul]

theorem helmholtzDoubleKernel_smul_right (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (νy : EuclideanSpace ℝ (Fin 2)) :
    helmholtzDoubleKernel k x y (c • νy) = (c : ℂ) * helmholtzDoubleKernel k x y νy := by
  simp only [helmholtzDoubleKernel_def, inner_smul_right, Complex.ofReal_mul]; ring

theorem helmholtzDoubleKernel_add_right (k : ℝ) (x y ν₁ ν₂ : EuclideanSpace ℝ (Fin 2)) :
    helmholtzDoubleKernel k x y (ν₁ + ν₂) =
      helmholtzDoubleKernel k x y ν₁ + helmholtzDoubleKernel k x y ν₂ := by
  simp only [helmholtzDoubleKernel_def, inner_add_right, Complex.ofReal_add, add_div]; ring

private lemma hasFDerivAt_norm_sub_right {x y : E₂} (hxy : x ≠ y) :
    HasFDerivAt (fun z : E₂ ↦ ‖x - z‖) (-((‖x - y‖)⁻¹ • innerSL ℝ (x - y))) y := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hd := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne')).comp_hasFDerivAt y (by
    simpa [Function.comp_def] using (hasStrictFDerivAt_norm_sq (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y)) :
    HasFDerivAt (fun z : E₂ ↦ ‖x - z‖ ^ 2)
      ((2 • innerSL ℝ (x - y)).comp (-ContinuousLinearMap.id ℝ E₂)) y)
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦
    (Real.sqrt_sq (norm_nonneg (x - z))).symm)).congr_fderiv ?_
  ext v; simp [Real.sqrt_sq hpos.le, smul_eq_mul, nsmul_eq_mul]
  field_simp [hpos.ne']

/-- Full Fréchet derivative of $z \mapsto G_k(x, z)$ at $y \ne x$ ($k > 0$). -/
theorem hasFDerivAt_helmholtzSingleKernel_right {k : ℝ} (hk : 0 < k)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    HasFDerivAt (fun z ↦ helmholtzSingleKernel k x z)
      (ContinuousLinearMap.smulRight (Complex.ofRealCLM.comp (innerSL ℝ (x - y)))
        ((Complex.I * (k : ℂ) / 4) * Complex.hankelH1Int 1 (k * ‖x - y‖) / (‖x - y‖ : ℂ))) y := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hd_kr := ((hasFDerivAt_norm_sub_right hxy).const_mul k).congr_fderiv
    (by ext v; simp [mul_assoc] : k • (-((‖x - y‖)⁻¹ • innerSL ℝ (x - y))) =
      -(k * (‖x - y‖)⁻¹) • innerSL ℝ (x - y))
  have hd_H := Complex.hasDerivAt_hankelH1Int 0 (mul_pos hk hpos)
  simp only [Int.cast_zero, zero_div, zero_mul, add_zero, zero_add] at hd_H
  refine ((hd_H.hasFDerivAt.comp y hd_kr).const_mul (Complex.I / 4)).congr_fderiv ?_
  ext v; simp only [smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.mpr hpos.ne']

theorem helmholtzDoubleKernel_eq_fderiv_right {k : ℝ} (hk : 0 < k)
    {x y νy : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    helmholtzDoubleKernel k x y νy = fderiv ℝ (fun z ↦ helmholtzSingleKernel k x z) y νy := by
  rw [(hasFDerivAt_helmholtzSingleKernel_right hk hxy).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, helmholtzDoubleKernel_def, smul_eq_mul]
  rw [real_inner_comm]; ring

theorem helmholtzDoubleKernel_eq_neg_fderiv_left {k : ℝ} (hk : 0 < k)
    {x y νy : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    helmholtzDoubleKernel k x y νy = -fderiv ℝ (fun z ↦ helmholtzSingleKernel k z y) x νy := by
  rw [show (fun z ↦ helmholtzSingleKernel k z y) = fun z ↦ helmholtzSingleKernel k y z from
      funext fun z ↦ helmholtzSingleKernel_comm k z y,
    ← helmholtzDoubleKernel_eq_fderiv_right hk hxy.symm, helmholtzDoubleKernel_def,
    helmholtzDoubleKernel_def, norm_sub_rev, ← neg_sub x y, inner_neg_left, Complex.ofReal_neg]
  ring

theorem contDiffOn_helmholtzDoubleKernel {k : ℝ} (hk : 0 < k) :
    ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        helmholtzDoubleKernel k p.1 p.2.1 p.2.2) {p | p.1 ≠ p.2.1} := by
  intro p hp; have hsub : p.1 - p.2.1 ≠ 0 := sub_ne_zero.mpr hp
  have hnorm_pos : 0 < ‖p.1 - p.2.1‖ := norm_pos_iff.mpr hsub
  have hd_diff : ContDiffAt ℝ ∞ (fun q : E₂ × E₂ × E₂ ↦ q.1 - q.2.1) p :=
    contDiffAt_fst.sub (contDiffAt_fst.comp p contDiffAt_snd)
  have hnorm := (contDiffAt_norm ℝ hsub).comp p hd_diff
  exact ((contDiffAt_const.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (hd_diff.inner ℝ (contDiffAt_snd.comp p contDiffAt_snd))).mul
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp p hnorm).inv
      (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')))).mul
    ((Complex.contDiffAt_hankelH1Int 1 (mul_pos hk hnorm_pos)).comp p
      (contDiffAt_const.mul hnorm))).contDiffWithinAt

/-- Off-diagonal Helmholtz PDE $\Delta_x K_k(x, y; \nu_y) + k^2 K_k(x, y; \nu_y) = 0$
($k > 0$, $x \ne y$). -/
theorem laplacian_helmholtzDoubleKernel_add_sq_eq_zero {k : ℝ} (hk : 0 < k)
    {x y νy : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    Δ (fun z ↦ helmholtzDoubleKernel k z y νy) x +
      (k : ℂ) ^ 2 * helmholtzDoubleKernel k x y νy = 0 := by
  let g : E₂ → ℂ := fun z ↦ helmholtzSingleKernel k z y
  have hg_cd : ContDiffAt ℝ ∞ g x := contDiffAt_helmholtzSingleKernel_left hk hxy
  have hnu : νy = νy 0 • Elasticity.planarBasis 0 + νy 1 • Elasticity.planarBasis 1 := by
    ext i; fin_cases i <;> simp [Elasticity.planarBasis_apply]
  have hlin (z : E₂) (hz : z ≠ y) : helmholtzDoubleKernel k z y νy =
      -((νy 0 : ℝ) • Elasticity.planarPartial 0 g z +
        (νy 1 : ℝ) • Elasticity.planarPartial 1 g z) := by
    rw [helmholtzDoubleKernel_eq_neg_fderiv_left hk hz]
    conv_lhs => rw [hnu]; simp only [map_add, map_smul, ← Elasticity.planarPartial_def]; rfl
  have hp0 := (hg_cd.of_le (by norm_num : (3 : ℕ∞ω) ≤ ∞)).planarPartial (m := 2) (by norm_num) 0
  have hp1 := (hg_cd.of_le (by norm_num : (3 : ℕ∞ω) ≤ ∞)).planarPartial (m := 2) (by norm_num) 1
  have hcomm (j : Fin 2) :
      Δ (Elasticity.planarPartial j g) x = -(k : ℂ) ^ 2 * Elasticity.planarPartial j g x := by
    have hlap_g : Elasticity.planarScalarLaplacian g =ᶠ[𝓝 x] fun z ↦ -(k : ℂ) ^ 2 * g z := by
      filter_upwards [eventually_ne_nhds hxy] with z hz
      have h0 := Elasticity.planarScalarLaplacian_helmholtzFundSol_add_sq_eq_zero hk hz
      simp only [g, helmholtzSingleKernel_eq_helmholtzFundSol]; linear_combination h0
    rw [Elasticity.laplacian_eq_planarScalarLaplacian (by fin_cases j <;> assumption),
      (hg_cd.of_le (by norm_num : (3 : ℕ∞ω) ≤ ∞)).planarScalarLaplacian_planarPartial j,
      Elasticity.planarPartial_congr_nhds j hlap_g, Elasticity.planarPartial_const_mul]
  rw [(laplacian_congr_nhds ((eventually_ne_nhds hxy).mono hlin)).eq_of_nhds, hlin x hxy]
  change Δ (-((νy 0 : ℝ) • Elasticity.planarPartial 0 g +
      (νy 1 : ℝ) • Elasticity.planarPartial 1 g)) x + _ = 0
  rw [laplacian_neg]
  change -(Δ ((fun z ↦ (νy 0 : ℝ) • Elasticity.planarPartial 0 g z) +
      fun z ↦ (νy 1 : ℝ) • Elasticity.planarPartial 1 g z) x) + _ = 0
  rw [(hp0.const_smul (νy 0)).laplacian_add (hp1.const_smul (νy 1))]
  change -(Δ ((νy 0 : ℝ) • Elasticity.planarPartial 0 g) x +
      Δ ((νy 1 : ℝ) • Elasticity.planarPartial 1 g) x) + _ = 0
  rw [laplacian_smul (νy 0) hp0, laplacian_smul (νy 1) hp1, hcomm 0, hcomm 1]
  simp only [Complex.real_smul]; ring

end HelmholtzKernels

/-! ### Section 2: Even Entire Bessel Cofactors and Colton--Kress Splitting -/

section ColtonKressSplitting

/-- Even entire cofactor $\widetilde{J}_0(s) = \sum_{j=0}^\infty \frac{(-1)^j}{(j!)^2 4^j} s^j$. -/
def besselJZeroSq (s : ℝ) : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ j / ((j.factorial : ℝ) ^ 2 * (4 : ℝ) ^ j) * s ^ j

theorem besselJZeroSq_def (s : ℝ) : besselJZeroSq s =
    ∑' j : ℕ, (-1 : ℝ) ^ j / ((j.factorial : ℝ) ^ 2 * (4 : ℝ) ^ j) * s ^ j := rfl

@[simp, grind =] theorem besselJZeroSq_apply (s : ℝ) : besselJZeroSq s =
    ∑' j : ℕ, (-1 : ℝ) ^ j / ((j.factorial : ℝ) ^ 2 * (4 : ℝ) ^ j) * s ^ j := rfl

/-- Even entire cofactor $\widetilde{J}_1(s)$. -/
def besselJOneDivSq (s : ℝ) : ℝ := ∑' j : ℕ, (-1 : ℝ) ^ j /
    ((j.factorial : ℝ) * ((j + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * j + 1)) * s ^ j

theorem besselJOneDivSq_def (s : ℝ) : besselJOneDivSq s = ∑' j : ℕ, (-1 : ℝ) ^ j /
    ((j.factorial : ℝ) * ((j + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * j + 1)) * s ^ j := rfl

@[simp, grind =] theorem besselJOneDivSq_apply (s : ℝ) : besselJOneDivSq s = ∑' j : ℕ,
    (-1 : ℝ) ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * j + 1)) * s ^ j :=
  rfl

/-- Even entire Neumann cofactor $\widetilde{Y}_0(s)$. -/
def besselYZeroSeriesSq (s : ℝ) : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ j * (2 * (harmonic j : ℝ)) / ((j.factorial : ℝ) ^ 2 * (4 : ℝ) ^ j) * s ^ j

theorem besselYZeroSeriesSq_def (s : ℝ) : besselYZeroSeriesSq s = ∑' j : ℕ,
    (-1 : ℝ) ^ j * (2 * (harmonic j : ℝ)) / ((j.factorial : ℝ) ^ 2 * (4 : ℝ) ^ j) * s ^ j := rfl

@[simp, grind =] theorem besselYZeroSeriesSq_apply (s : ℝ) : besselYZeroSeriesSq s = ∑' j : ℕ,
    (-1 : ℝ) ^ j * (2 * (harmonic j : ℝ)) / ((j.factorial : ℝ) ^ 2 * (4 : ℝ) ^ j) * s ^ j := rfl

/-- Even entire Neumann cofactor $\widetilde{Y}_1(s)$. -/
def besselYOneDivSq (s : ℝ) : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ j * ((harmonic j : ℝ) + (harmonic (j + 1) : ℝ)) /
    ((j.factorial : ℝ) * ((j + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * j + 1)) * s ^ j

theorem besselYOneDivSq_def (s : ℝ) : besselYOneDivSq s =
    ∑' j : ℕ, (-1 : ℝ) ^ j * ((harmonic j : ℝ) + (harmonic (j + 1) : ℝ)) /
      ((j.factorial : ℝ) * ((j + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * j + 1)) * s ^ j := rfl

@[simp, grind =] theorem besselYOneDivSq_apply (s : ℝ) : besselYOneDivSq s =
    ∑' j : ℕ, (-1 : ℝ) ^ j * ((harmonic j : ℝ) + (harmonic (j + 1) : ℝ)) /
      ((j.factorial : ℝ) * ((j + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * j + 1)) * s ^ j := rfl

private lemma harmonic_nonneg_real (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
  induction n with | zero => simp | succ n ih => rw [harmonic_succ]; push_cast; positivity

private lemma harmonic_le_nat (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  induction n with | zero => simp | succ n ih =>
    rw [harmonic_succ]; push_cast
    linarith [inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)] : (1 : ℝ) ≤ n + 1)]

private lemma analyticOnNhd_of_coeff_bound {a : ℕ → ℝ}
    (ha : ∀ j : ℕ, |a j| ≤ 2 * (1 / 4 : ℝ) ^ j / (j.factorial : ℝ)) :
    AnalyticOnNhd ℝ (fun s : ℝ ↦ ∑' j : ℕ, a j * s ^ j) Set.univ := by
  set p := FormalMultilinearSeries.ofScalars ℝ a
  have hrad : p.radius = ⊤ := FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun R ↦
    .of_norm_bounded ((Real.summable_pow_div_factorial ((1 / 4 : ℝ) * (R : ℝ))).mul_left 2)
      fun j ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow, mul_div_assoc]
        exact (mul_le_mul_of_nonneg_right (by simp [p, Real.norm_eq_abs]) (by positivity)).trans
          ((mul_le_mul_of_nonneg_right (ha j) (by positivity)).trans_eq (by ring))
  have hpow := p.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
  rw [show (fun s : ℝ ↦ ∑' j : ℕ, a j * s ^ j) = p.sum from funext fun s ↦ by
    rw [FormalMultilinearSeries.sum]; exact tsum_congr fun j ↦ by simp [p, mul_comm]]
  exact fun _ _ ↦ hpow.analyticAt_of_mem (by simp [hrad])

private lemma summable_of_coeff_bound {a : ℕ → ℝ}
    (ha : ∀ j : ℕ, |a j| ≤ 2 * (1 / 4 : ℝ) ^ j / (j.factorial : ℝ)) (s : ℝ) :
    Summable (fun j : ℕ ↦ a j * s ^ j) :=
  .of_norm_bounded ((Real.summable_pow_div_factorial ((1 / 4 : ℝ) * |s|)).mul_left 2) fun j ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact (mul_le_mul_of_nonneg_right (ha j) (by positivity)).trans_eq (by rw [mul_pow]; ring)

private lemma coeff_bound_gen {c den : ℝ} {j : ℕ} (hc0 : 0 ≤ c) (hden : 0 < den)
    (hle : c * ((4 : ℝ) ^ j * (j.factorial : ℝ)) ≤ 2 * den) :
    |(-1 : ℝ) ^ j * c / den| ≤ 2 * (1 / 4 : ℝ) ^ j / (j.factorial : ℝ) := by
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hc0,
    abs_of_pos hden, show (2 : ℝ) * (1 / 4 : ℝ) ^ j / (j.factorial : ℝ) =
      2 / ((4 : ℝ) ^ j * (j.factorial : ℝ)) by rw [div_pow, one_pow]; ring]
  exact (div_le_div_iff₀ hden (by positivity)).mpr hle

private lemma coeff_bound_zero_like {c : ℝ} {j : ℕ} (hc0 : 0 ≤ c) (hc : c ≤ 2 * (j.factorial : ℝ)) :
    |(-1 : ℝ) ^ j * c / ((j.factorial : ℝ) ^ 2 * (4 : ℝ) ^ j)| ≤
      2 * (1 / 4 : ℝ) ^ j / (j.factorial : ℝ) :=
  coeff_bound_gen hc0 (by positivity) (by calc c * ((4 : ℝ) ^ j * (j.factorial : ℝ))
      ≤ (2 * (j.factorial : ℝ)) * ((4 : ℝ) ^ j * (j.factorial : ℝ)) := by gcongr
    _ = 2 * ((j.factorial : ℝ) ^ 2 * (4 : ℝ) ^ j) := by ring)

private lemma coeff_bound_one_like {c : ℝ} {j : ℕ} (hc0 : 0 ≤ c)
    (hc : c ≤ 2 * ((j + 1).factorial : ℝ)) :
    |(-1 : ℝ) ^ j * c / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * j + 1))| ≤
      2 * (1 / 4 : ℝ) ^ j / (j.factorial : ℝ) := by
  refine coeff_bound_gen hc0 (by positivity) ?_
  have h2j : (4 : ℝ) ^ j ≤ (2 : ℝ) ^ (2 * j + 1) := by
    rw [pow_add, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, pow_one]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 4) j]
  calc c * ((4 : ℝ) ^ j * (j.factorial : ℝ))
      ≤ (2 * ((j + 1).factorial : ℝ)) * ((2 : ℝ) ^ (2 * j + 1) * (j.factorial : ℝ)) := by gcongr
    _ = 2 * ((j.factorial : ℝ) * ((j + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * j + 1)) := by ring

private lemma coeff_bound_besselJOneDivSq (j : ℕ) :
    |(-1 : ℝ) ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * j + 1))| ≤
      2 * (1 / 4 : ℝ) ^ j / (j.factorial : ℝ) := by
  simpa using coeff_bound_one_like zero_le_one
    (by linarith [show (1 : ℝ) ≤ (j + 1).factorial by exact_mod_cast Nat.factorial_pos (j + 1)])

private lemma coeff_bound_besselYOneDivSq (j : ℕ) :
    |(-1 : ℝ) ^ j * ((harmonic j : ℝ) + (harmonic (j + 1) : ℝ)) /
        ((j.factorial : ℝ) * ((j + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * j + 1))| ≤
      2 * (1 / 4 : ℝ) ^ j / (j.factorial : ℝ) :=
  coeff_bound_one_like (add_nonneg (harmonic_nonneg_real j) (harmonic_nonneg_real (j + 1))) (by
    linarith [(harmonic_le_nat j).trans (Nat.cast_le.mpr (Nat.le_succ j)), harmonic_le_nat (j + 1),
      show ((j + 1 : ℕ) : ℝ) ≤ ((j + 1).factorial : ℝ) from
        Nat.cast_le.mpr (Nat.self_le_factorial (j + 1))])

theorem besselJZeroSq_zero : besselJZeroSq 0 = 1 := by
  rw [besselJZeroSq_def, tsum_eq_single 0] <;> simp +contextual

theorem besselJOneDivSq_zero : besselJOneDivSq 0 = 1 / 2 := by
  rw [besselJOneDivSq_def, tsum_eq_single 0] <;> simp +contextual

theorem besselYZeroSeriesSq_zero : besselYZeroSeriesSq 0 = 0 := by
  rw [besselYZeroSeriesSq_def, tsum_eq_single 0] <;> simp +contextual

theorem besselYOneDivSq_zero : besselYOneDivSq 0 = 1 / 2 := by
  rw [besselYOneDivSq_def, tsum_eq_single 0] <;> simp +contextual

theorem analyticOnNhd_besselJZeroSq : AnalyticOnNhd ℝ besselJZeroSq Set.univ :=
  analyticOnNhd_of_coeff_bound fun j ↦ by
    simpa using coeff_bound_zero_like zero_le_one
      (by linarith [show (1 : ℝ) ≤ j.factorial by exact_mod_cast Nat.factorial_pos j])

theorem analyticOnNhd_besselJOneDivSq : AnalyticOnNhd ℝ besselJOneDivSq Set.univ :=
  analyticOnNhd_of_coeff_bound coeff_bound_besselJOneDivSq

theorem analyticOnNhd_besselYZeroSeriesSq : AnalyticOnNhd ℝ besselYZeroSeriesSq Set.univ :=
  analyticOnNhd_of_coeff_bound fun j ↦
    coeff_bound_zero_like (mul_nonneg zero_le_two (harmonic_nonneg_real j))
      (mul_le_mul_of_nonneg_left
        ((harmonic_le_nat j).trans (Nat.cast_le.mpr (Nat.self_le_factorial j))) zero_le_two)

theorem analyticOnNhd_besselYOneDivSq : AnalyticOnNhd ℝ besselYOneDivSq Set.univ :=
  analyticOnNhd_of_coeff_bound coeff_bound_besselYOneDivSq

theorem besselJZeroSq_sq (x : ℝ) : besselJZeroSq (x ^ 2) = Real.besselJ (0 : ℤ) x := by
  have hs := Real.hasSum_besselJ_natCast 0 x; simp only [Nat.cast_zero] at hs
  rw [besselJZeroSq_def, Int.cast_zero]
  exact (hs.congr_fun fun j ↦ by
    simp_rw [add_zero, div_pow, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]; ring).tsum_eq

theorem mul_besselJOneDivSq_sq (x : ℝ) : x * besselJOneDivSq (x ^ 2) = Real.besselJ (1 : ℤ) x := by
  have hs := (summable_of_coeff_bound coeff_bound_besselJOneDivSq (x ^ 2)).hasSum.mul_left x
  rw [← besselJOneDivSq_def] at hs
  exact hs.unique ((Real.hasSum_besselJ_natCast 1 x).congr_fun fun j ↦ by
    simp_rw [div_pow, pow_add, pow_one, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]; ring)

theorem besselYZeroSeriesSq_sq (x : ℝ) :
    besselYZeroSeriesSq (x ^ 2) = Real.besselYSeriesNat 0 x := by
  rw [besselYZeroSeriesSq_def]
  exact ((Real.hasSum_besselYSeriesNat 0 x).congr_fun fun j ↦ by
    simp_rw [add_zero, div_pow, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]; ring).tsum_eq

theorem mul_besselYOneDivSq_sq (x : ℝ) :
    x * besselYOneDivSq (x ^ 2) = Real.besselYSeriesNat 1 x := by
  have hs := (summable_of_coeff_bound coeff_bound_besselYOneDivSq (x ^ 2)).hasSum.mul_left x
  rw [← besselYOneDivSq_def] at hs
  exact hs.unique ((Real.hasSum_besselYSeriesNat 1 x).congr_fun fun j ↦ by
    simp_rw [div_pow, pow_add, pow_one, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]; ring)

/-- Smooth logarithmic cofactor $A_k(x, y) = -\frac{1}{4\pi} \widetilde{J}_0(k^2 \|x - y\|^2)$. -/
def helmholtzSingleLogFactor (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  -(1 / (4 * (Real.pi : ℂ))) * (besselJZeroSq (k ^ 2 * ‖x - y‖ ^ 2) : ℂ)

theorem helmholtzSingleLogFactor_def (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    helmholtzSingleLogFactor k x y =
      -(1 / (4 * (Real.pi : ℂ))) * (besselJZeroSq (k ^ 2 * ‖x - y‖ ^ 2) : ℂ) := rfl

@[simp, grind =] theorem helmholtzSingleLogFactor_apply (k : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) : helmholtzSingleLogFactor k x y =
      -(1 / (4 * (Real.pi : ℂ))) * (besselJZeroSq (k ^ 2 * ‖x - y‖ ^ 2) : ℂ) := rfl

/-- Smooth analytic remainder $B_k(x, y)$ in the Colton--Kress single-layer splitting. -/
def helmholtzSingleSmoothPart (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (Complex.I / 4 - 1 / (2 * (Real.pi : ℂ)) *
      ((Real.log (k / 2) : ℂ) + (Real.eulerMascheroniConstant : ℂ))) *
    (besselJZeroSq (k ^ 2 * ‖x - y‖ ^ 2) : ℂ) +
  (1 / (4 * (Real.pi : ℂ))) * (besselYZeroSeriesSq (k ^ 2 * ‖x - y‖ ^ 2) : ℂ)

theorem helmholtzSingleSmoothPart_def (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    helmholtzSingleSmoothPart k x y = (Complex.I / 4 - 1 / (2 * (Real.pi : ℂ)) *
        ((Real.log (k / 2) : ℂ) + (Real.eulerMascheroniConstant : ℂ))) *
      (besselJZeroSq (k ^ 2 * ‖x - y‖ ^ 2) : ℂ) +
    (1 / (4 * (Real.pi : ℂ))) * (besselYZeroSeriesSq (k ^ 2 * ‖x - y‖ ^ 2) : ℂ) := rfl

@[simp, grind =] theorem helmholtzSingleSmoothPart_apply (k : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) : helmholtzSingleSmoothPart k x y =
      (Complex.I / 4 - 1 / (2 * (Real.pi : ℂ)) *
          ((Real.log (k / 2) : ℂ) + (Real.eulerMascheroniConstant : ℂ))) *
        (besselJZeroSq (k ^ 2 * ‖x - y‖ ^ 2) : ℂ) +
      (1 / (4 * (Real.pi : ℂ))) * (besselYZeroSeriesSq (k ^ 2 * ‖x - y‖ ^ 2) : ℂ) := rfl

/-- Smooth logarithmic cofactor $C_k(x, y; \nu_y)$ in the Colton--Kress double-layer splitting. -/
def helmholtzDoubleLogFactor (k : ℝ) (x y νy : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  -((k : ℂ) ^ 2 / (4 * (Real.pi : ℂ))) * (inner ℝ (x - y) νy : ℂ) *
    (besselJOneDivSq (k ^ 2 * ‖x - y‖ ^ 2) : ℂ)

theorem helmholtzDoubleLogFactor_def (k : ℝ) (x y νy : EuclideanSpace ℝ (Fin 2)) :
    helmholtzDoubleLogFactor k x y νy = -((k : ℂ) ^ 2 / (4 * (Real.pi : ℂ))) *
      (inner ℝ (x - y) νy : ℂ) * (besselJOneDivSq (k ^ 2 * ‖x - y‖ ^ 2) : ℂ) := rfl

@[simp, grind =] theorem helmholtzDoubleLogFactor_apply (k : ℝ)
    (x y νy : EuclideanSpace ℝ (Fin 2)) : helmholtzDoubleLogFactor k x y νy =
      -((k : ℂ) ^ 2 / (4 * (Real.pi : ℂ))) * (inner ℝ (x - y) νy : ℂ) *
        (besselJOneDivSq (k ^ 2 * ‖x - y‖ ^ 2) : ℂ) := rfl

/-- Smooth analytic remainder $D_k(x, y; \nu_y)$ in the Colton--Kress double-layer splitting. -/
def helmholtzDoubleSmoothPart (k : ℝ) (x y νy : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (inner ℝ (x - y) νy : ℂ) * (k : ℂ) ^ 2 *
    ((Complex.I / 4 - 1 / (2 * (Real.pi : ℂ)) *
        ((Real.log (k / 2) : ℂ) + (Real.eulerMascheroniConstant : ℂ))) *
      (besselJOneDivSq (k ^ 2 * ‖x - y‖ ^ 2) : ℂ) +
    (1 / (4 * (Real.pi : ℂ))) * (besselYOneDivSq (k ^ 2 * ‖x - y‖ ^ 2) : ℂ))

theorem helmholtzDoubleSmoothPart_def (k : ℝ) (x y νy : EuclideanSpace ℝ (Fin 2)) :
    helmholtzDoubleSmoothPart k x y νy = (inner ℝ (x - y) νy : ℂ) * (k : ℂ) ^ 2 *
      ((Complex.I / 4 - 1 / (2 * (Real.pi : ℂ)) *
          ((Real.log (k / 2) : ℂ) + (Real.eulerMascheroniConstant : ℂ))) *
        (besselJOneDivSq (k ^ 2 * ‖x - y‖ ^ 2) : ℂ) +
      (1 / (4 * (Real.pi : ℂ))) * (besselYOneDivSq (k ^ 2 * ‖x - y‖ ^ 2) : ℂ)) := rfl

@[simp, grind =] theorem helmholtzDoubleSmoothPart_apply (k : ℝ)
    (x y νy : EuclideanSpace ℝ (Fin 2)) : helmholtzDoubleSmoothPart k x y νy =
      (inner ℝ (x - y) νy : ℂ) * (k : ℂ) ^ 2 *
        ((Complex.I / 4 - 1 / (2 * (Real.pi : ℂ)) *
            ((Real.log (k / 2) : ℂ) + (Real.eulerMascheroniConstant : ℂ))) *
          (besselJOneDivSq (k ^ 2 * ‖x - y‖ ^ 2) : ℂ) +
        (1 / (4 * (Real.pi : ℂ))) * (besselYOneDivSq (k ^ 2 * ‖x - y‖ ^ 2) : ℂ)) := rfl

private lemma analyticOnNhd_bessel_clm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) (k : ℝ) (A : X →L[ℝ] E₂) :
    AnalyticOnNhd ℝ (fun p : X ↦ (f (k ^ 2 * ‖A p‖ ^ 2) : ℂ)) Set.univ := by
  let L0 := (EuclideanSpace.proj 0).comp A; let L1 := (EuclideanSpace.proj 1).comp A
  have harg : AnalyticOnNhd ℝ (fun p : X ↦ k ^ 2 * ((L0 p) ^ 2 + (L1 p) ^ 2)) Set.univ :=
    analyticOnNhd_const.mul
      (((L0.analyticOnNhd Set.univ).pow 2).add ((L1.analyticOnNhd Set.univ).pow 2))
  exact ((Complex.ofRealCLM.analyticOnNhd Set.univ).comp
    (hf.comp harg (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)).congr isOpen_univ fun p _ ↦
    congrArg (fun t ↦ (f (k ^ 2 * t) : ℂ))
      (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [L0, L1])

private noncomputable abbrev pairDiffCLM : E₂ × E₂ →L[ℝ] E₂ :=
  ContinuousLinearMap.fst ℝ E₂ E₂ - ContinuousLinearMap.snd ℝ E₂ E₂

private noncomputable abbrev tripleDiffCLM : E₂ × E₂ × E₂ →L[ℝ] E₂ :=
  ContinuousLinearMap.fst ℝ E₂ (E₂ × E₂) -
    (ContinuousLinearMap.fst ℝ E₂ E₂).comp (ContinuousLinearMap.snd ℝ E₂ (E₂ × E₂))

private lemma analyticOnNhd_inner_sub_triple :
    AnalyticOnNhd ℝ (fun p : E₂ × E₂ × E₂ ↦ (inner ℝ (p.1 - p.2.1) p.2.2 : ℂ)) Set.univ := by
  let nuCLM := (ContinuousLinearMap.snd ℝ E₂ E₂).comp (ContinuousLinearMap.snd ℝ E₂ (E₂ × E₂))
  let d0 := (EuclideanSpace.proj 0).comp tripleDiffCLM
  let d1 := (EuclideanSpace.proj 1).comp tripleDiffCLM
  let n0 := (EuclideanSpace.proj 0).comp nuCLM; let n1 := (EuclideanSpace.proj 1).comp nuCLM
  have han : AnalyticOnNhd ℝ (fun p : E₂ × E₂ × E₂ ↦ inner ℝ (p.1 - p.2.1) p.2.2) Set.univ := by
    rw [show (fun p : E₂ × E₂ × E₂ ↦ inner ℝ (p.1 - p.2.1) p.2.2) =
        fun p ↦ d0 p * n0 p + d1 p * n1 p from funext fun p ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [d0, d1, n0, n1, nuCLM, mul_comm]]
    exact ((d0.analyticOnNhd Set.univ).mul (n0.analyticOnNhd Set.univ)).add
      ((d1.analyticOnNhd Set.univ).mul (n1.analyticOnNhd Set.univ))
  exact (Complex.ofRealCLM.analyticOnNhd Set.univ).comp han (Set.mapsTo_univ _ _)

theorem analyticOnNhd_helmholtzSingleLogFactor (k : ℝ) :
    AnalyticOnNhd ℝ (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      helmholtzSingleLogFactor k p.1 p.2) Set.univ :=
  analyticOnNhd_const.mul (analyticOnNhd_bessel_clm analyticOnNhd_besselJZeroSq k pairDiffCLM)

theorem analyticOnNhd_helmholtzSingleSmoothPart (k : ℝ) :
    AnalyticOnNhd ℝ (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      helmholtzSingleSmoothPart k p.1 p.2) Set.univ :=
  (analyticOnNhd_const.mul
      (analyticOnNhd_bessel_clm analyticOnNhd_besselJZeroSq k pairDiffCLM)).add
    (analyticOnNhd_const.mul
      (analyticOnNhd_bessel_clm analyticOnNhd_besselYZeroSeriesSq k pairDiffCLM))

theorem analyticOnNhd_helmholtzDoubleLogFactor (k : ℝ) :
    AnalyticOnNhd ℝ
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        helmholtzDoubleLogFactor k p.1 p.2.1 p.2.2) Set.univ :=
  (analyticOnNhd_const.mul analyticOnNhd_inner_sub_triple).mul
    (analyticOnNhd_bessel_clm analyticOnNhd_besselJOneDivSq k tripleDiffCLM)

theorem analyticOnNhd_helmholtzDoubleSmoothPart (k : ℝ) :
    AnalyticOnNhd ℝ
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        helmholtzDoubleSmoothPart k p.1 p.2.1 p.2.2) Set.univ :=
  (analyticOnNhd_inner_sub_triple.mul analyticOnNhd_const).mul
    ((analyticOnNhd_const.mul
        (analyticOnNhd_bessel_clm analyticOnNhd_besselJOneDivSq k tripleDiffCLM)).add
      (analyticOnNhd_const.mul
        (analyticOnNhd_bessel_clm analyticOnNhd_besselYOneDivSq k tripleDiffCLM)))

/-- **Colton--Kress splitting of `helmholtzSingleKernel`**: for $k > 0$ and $x \ne y$,
$G_k(x, y) = A_k(x, y) \log(\|x - y\|^2) + B_k(x, y)$. -/
theorem helmholtzSingleKernel_eq_coltonKress {k : ℝ} (hk : 0 < k)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) : helmholtzSingleKernel k x y =
      helmholtzSingleLogFactor k x y * (Real.log (‖x - y‖ ^ 2) : ℂ) +
        helmholtzSingleSmoothPart k x y := by
  set r : ℝ := ‖x - y‖; have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  rw [helmholtzSingleKernel_def, show ‖x - y‖ = r from rfl, Complex.hankelH1Int_def,
    Real.besselYInt_zero_order, Real.besselYNat_of_pos 0 (mul_pos hk hr),
    Real.besselYSingularNat_zero, mul_zero, sub_zero, helmholtzSingleLogFactor_def,
    helmholtzSingleSmoothPart_def, show ‖x - y‖ = r from rfl,
    show besselJZeroSq (k ^ 2 * r ^ 2) = Real.besselJ (0 : ℤ) (k * r) by
      rw [show k ^ 2 * r ^ 2 = (k * r) ^ 2 by ring, besselJZeroSq_sq],
    show besselYZeroSeriesSq (k ^ 2 * r ^ 2) = Real.besselYSeriesNat 0 (k * r) by
      rw [show k ^ 2 * r ^ 2 = (k * r) ^ 2 by ring, besselYZeroSeriesSq_sq],
    show Real.log (k * r / 2) = (1 / 2 : ℝ) * Real.log (r ^ 2) + Real.log (k / 2) by
      rw [mul_div_right_comm, Real.log_mul (div_pos hk zero_lt_two).ne' hr.ne',
        Real.log_pow, Nat.cast_ofNat]; ring]
  simp only [Nat.cast_zero, Int.cast_zero, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring_nf; simp [Complex.I_sq]; ring

/-- **Colton--Kress splitting of `helmholtzDoubleKernel`**: for $k > 0$ and $x \ne y$,
$K_k(x, y; \nu_y) = K(x, y; \nu_y) + C_k(x, y; \nu_y) \log(\|x - y\|^2) + D_k(x, y; \nu_y)$. -/
theorem helmholtzDoubleKernel_eq_coltonKress {k : ℝ} (hk : 0 < k)
    {x y νy : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) : helmholtzDoubleKernel k x y νy =
      (doubleLayerKernel x y νy : ℂ) + helmholtzDoubleLogFactor k x y νy *
        (Real.log (‖x - y‖ ^ 2) : ℂ) + helmholtzDoubleSmoothPart k x y νy := by
  set r : ℝ := ‖x - y‖; have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [helmholtzDoubleKernel_def, show ‖x - y‖ = r from rfl, Complex.hankelH1Int_def,
    show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, Real.besselYInt_natCast_of_pos 1 (mul_pos hk hr),
    show Real.besselYSingularNat 1 (k * r) = 2 / (k * r) by
      simp [Real.besselYSingularNat_def, inv_div],
    doubleLayerKernel_def, show ‖x - y‖ = r from rfl, helmholtzDoubleLogFactor_def,
    helmholtzDoubleSmoothPart_def, show ‖x - y‖ = r from rfl,
    show (besselJOneDivSq (k ^ 2 * r ^ 2) : ℂ) =
        (Real.besselJ (1 : ℤ) (k * r) : ℂ) / ((k : ℂ) * (r : ℂ)) by
      rw [← show (k * r) * besselJOneDivSq (k ^ 2 * r ^ 2) = Real.besselJ (1 : ℤ) (k * r) by
        rw [show k ^ 2 * r ^ 2 = (k * r) ^ 2 by ring, mul_besselJOneDivSq_sq],
        Complex.ofReal_mul, Complex.ofReal_mul]; field_simp [hk_c, hr_c],
    show (besselYOneDivSq (k ^ 2 * r ^ 2) : ℂ) =
        (Real.besselYSeriesNat 1 (k * r) : ℂ) / ((k : ℂ) * (r : ℂ)) by
      rw [← show (k * r) * besselYOneDivSq (k ^ 2 * r ^ 2) = Real.besselYSeriesNat 1 (k * r) by
        rw [show k ^ 2 * r ^ 2 = (k * r) ^ 2 by ring, mul_besselYOneDivSq_sq],
        Complex.ofReal_mul, Complex.ofReal_mul]; field_simp [hk_c, hr_c],
    show Real.log (k * r / 2) = (1 / 2 : ℝ) * Real.log (r ^ 2) + Real.log (k / 2) by
      rw [mul_div_right_comm, Real.log_mul (div_pos hk zero_lt_two).ne' hr.ne',
        Real.log_pow, Nat.cast_ofNat]; ring]
  simp only [Nat.cast_one, Int.cast_one, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
  field_simp [hk_c, hr_c, hpi_c]; ring_nf; simp [Complex.I_sq]; ring

end ColtonKressSplitting

/-! ### Section 3: Parametrized Helmholtz Layer Potentials and Off-Curve PDE -/

section LayerPotentials

/-- Parametrized 2D Helmholtz single-layer potential. -/
def helmholtzSingleLayerPotential (k : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (ψ : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ t in a..b, helmholtzSingleKernel k x (γ t) * (curveSpeed (deriv γ) t : ℂ) * ψ t

theorem helmholtzSingleLayerPotential_def (k : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (ψ : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : helmholtzSingleLayerPotential k γ a b ψ x =
      ∫ t in a..b, helmholtzSingleKernel k x (γ t) * (curveSpeed (deriv γ) t : ℂ) * ψ t := rfl

@[simp, grind =] theorem helmholtzSingleLayerPotential_apply (k : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (ψ : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzSingleLayerPotential k γ a b ψ x =
      ∫ t in a..b, helmholtzSingleKernel k x (γ t) * (curveSpeed (deriv γ) t : ℂ) * ψ t := rfl

/-- Parametrized 2D Helmholtz double-layer potential. -/
def helmholtzDoubleLayerPotential (k : ℝ) (γ ν : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (ψ : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ t in a..b, helmholtzDoubleKernel k x (γ t) (ν t) * (curveSpeed (deriv γ) t : ℂ) * ψ t

theorem helmholtzDoubleLayerPotential_def (k : ℝ) (γ ν : ℝ → EuclideanSpace ℝ (Fin 2))
    (a b : ℝ) (ψ : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzDoubleLayerPotential k γ ν a b ψ x = ∫ t in a..b,
      helmholtzDoubleKernel k x (γ t) (ν t) * (curveSpeed (deriv γ) t : ℂ) * ψ t := rfl

@[simp, grind =] theorem helmholtzDoubleLayerPotential_apply (k : ℝ)
    (γ ν : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (ψ : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzDoubleLayerPotential k γ ν a b ψ x = ∫ t in a..b,
      helmholtzDoubleKernel k x (γ t) (ν t) * (curveSpeed (deriv γ) t : ℂ) * ψ t := rfl

theorem helmholtzSingleLayerPotential_zero_density (k : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzSingleLayerPotential k γ a b 0 x = 0 := by simp

theorem helmholtzDoubleLayerPotential_zero_density (k : ℝ)
    (γ ν : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzDoubleLayerPotential k γ ν a b 0 x = 0 := by simp

theorem helmholtzSingleLayerPotential_smul_density (k : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (a b : ℝ) (c : ℂ) (ψ : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzSingleLayerPotential k γ a b (fun t ↦ c * ψ t) x =
      c * helmholtzSingleLayerPotential k γ a b ψ x := by
  simp only [helmholtzSingleLayerPotential_def, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

theorem helmholtzDoubleLayerPotential_smul_density (k : ℝ) (γ ν : ℝ → EuclideanSpace ℝ (Fin 2))
    (a b : ℝ) (c : ℂ) (ψ : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzDoubleLayerPotential k γ ν a b (fun t ↦ c * ψ t) x =
      c * helmholtzDoubleLayerPotential k γ ν a b ψ x := by
  simp only [helmholtzDoubleLayerPotential_def, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma integrable_comap_speed_mul_re_im {a b : ℝ} (hab : a ≤ b) {s : ℝ → ℝ}
    (hs : ContinuousOn s (Set.Icc a b)) {ψ : ℝ → ℂ} (hψ : IntervalIntegrable ψ volume a b) :
    Integrable (fun t : Set.Icc a b ↦ s t.1 * (ψ t.1).re)
        (volume.comap ((↑) : Set.Icc a b → ℝ)) ∧
      Integrable (fun t : Set.Icc a b ↦ s t.1 * (ψ t.1).im)
        (volume.comap ((↑) : Set.Icc a b → ℝ)) := by
  have hψ_icc := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hψ).congr_set_ae
    Ioc_ae_eq_Icc.symm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hs
  have hbd : ∀ᵐ t ∂volume.restrict (Set.Icc a b), ‖s t‖ ≤ M :=
    (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun t ht ↦ hM t ht)
  have hm := hs.aestronglyMeasurable (μ := volume) measurableSet_Icc
  exact ⟨(integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp
      ((Complex.reCLM.integrable_comp hψ_icc).bdd_mul hm hbd),
    (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp
      ((Complex.imCLM.integrable_comp hψ_icc).bdd_mul hm hbd)⟩

private lemma real_weight_layer_pde {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {a b k : ℝ} {ι : Set.Icc a b → P} (hι : Continuous ι)
    {g : Set.Icc a b → ℝ} (hg : Integrable g (volume.comap ((↑) : Set.Icc a b → ℝ)))
    {W : Set (E₂ × P)} (hW : IsOpen W) {G : E₂ × P → ℂ} (hG : ContDiffOn ℝ 2 G W)
    {x : E₂} (hxW : ∀ t : Set.Icc a b, (x, ι t) ∈ W)
    (hGpde : ∀ t : Set.Icc a b, Δ (fun z ↦ G (z, ι t)) x = -(k : ℂ) ^ 2 * G (x, ι t)) :
    Δ (fun y ↦ ∫ t : Set.Icc a b, g t • G (y, ι t)
      ∂(volume.comap ((↑) : Set.Icc a b → ℝ))) x = -(k : ℂ) ^ 2 *
        ∫ t : Set.Icc a b, g t • G (x, ι t) ∂(volume.comap ((↑) : Set.Icc a b → ℝ)) := by
  rw [TauCeti.laplacian_integral_smul_of_contDiffOn hg hι hW hG hxW,
    show (fun t : Set.Icc a b ↦ g t • Δ (fun z ↦ G (z, ι t)) x) =
      fun t : Set.Icc a b ↦ -(k : ℂ) ^ 2 * (g t • G (x, ι t)) from funext fun t ↦ by
        rw [hGpde t]; simp [Complex.real_smul]; ring, integral_const_mul]

private lemma compact_param_layer_smooth_and_pde {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {k : ℝ} {γ : ℝ → E₂} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Set.Icc a b)) (hspeed : ContinuousOn (curveSpeed (deriv γ)) (Set.Icc a b))
    {ψ : ℝ → ℂ} (hψ : IntervalIntegrable ψ volume a b)
    {ι_amb : ℝ → P} (hι_amb : ContinuousOn ι_amb (Set.Icc a b))
    {W : Set (E₂ × P)} (hW : IsOpen W) {F : E₂ × P → ℂ} (hF : ContDiffOn ℝ ∞ F W)
    (hUW : ∀ x ∈ {x : E₂ | x ∉ γ '' Set.Icc a b}, ∀ t ∈ Set.Icc a b, (x, ι_amb t) ∈ W)
    (hPDE : ∀ x ∈ {x : E₂ | x ∉ γ '' Set.Icc a b}, ∀ t ∈ Set.Icc a b,
      Δ (fun z ↦ F (z, ι_amb t)) x + (k : ℂ) ^ 2 * F (x, ι_amb t) = 0) :
    ContDiffOn ℝ ∞
        (fun x ↦ ∫ t in a..b, F (x, ι_amb t) * (curveSpeed (deriv γ) t : ℂ) * ψ t)
        {x | x ∉ γ '' Set.Icc a b} ∧
      ∀ x ∈ {x : E₂ | x ∉ γ '' Set.Icc a b},
        Δ (fun x ↦ ∫ t in a..b, F (x, ι_amb t) * (curveSpeed (deriv γ) t : ℂ) * ψ t) x +
          (k : ℂ) ^ 2 *
            (∫ t in a..b, F (x, ι_amb t) * (curveSpeed (deriv γ) t : ℂ) * ψ t) = 0 := by
  let U : Set E₂ := {x | x ∉ γ '' Set.Icc a b}; let ι : Set.Icc a b → P := fun t ↦ ι_amb t.1
  have hU_open : IsOpen U := (isCompact_Icc.image_of_continuousOn hγ).isClosed.isOpen_compl
  have hι : Continuous ι := continuousOn_iff_continuous_domRestrict.mp hι_amb
  obtain ⟨hg₁, hg₂⟩ := integrable_comap_speed_mul_re_im hab hspeed hψ
  let F₂ : E₂ × P → ℂ := fun p ↦ Complex.I * F p
  have hF₂ : ContDiffOn ℝ ∞ F₂ W := contDiffOn_const.mul hF
  let u₁ : E₂ → ℂ := fun x ↦ ∫ t : Set.Icc a b, (curveSpeed (deriv γ) t.1 * (ψ t.1).re) •
    F (x, ι t) ∂(volume.comap ((↑) : Set.Icc a b → ℝ))
  let u₂ : E₂ → ℂ := fun x ↦ ∫ t : Set.Icc a b, (curveSpeed (deriv γ) t.1 * (ψ t.1).im) •
    F₂ (x, ι t) ∂(volume.comap ((↑) : Set.Icc a b → ℝ))
  have hUW' : ∀ x ∈ U, ∀ t : Set.Icc a b, (x, ι t) ∈ W := fun x hx t ↦ hUW x hx t.1 t.2
  have hu₁ := TauCeti.contDiffOn_integral_smul_of_contDiffOn hg₁ hι hW hF hUW'
  have hu₂ := TauCeti.contDiffOn_integral_smul_of_contDiffOn hg₂ hι hW hF₂ hUW'
  have heq : ∀ x ∈ U, (∫ t in a..b, F (x, ι_amb t) * (curveSpeed (deriv γ) t : ℂ) * ψ t) =
      u₁ x + u₂ x := fun x hx ↦ by
    rw [← integral_add
      (TauCeti.integrable_smul_of_continuousOn (μ := _) hg₁ hι hF.continuousOn (hUW' x hx))
      (TauCeti.integrable_smul_of_continuousOn (μ := _) hg₂ hι hF₂.continuousOn (hUW' x hx)),
      show (fun t : Set.Icc a b ↦ (curveSpeed (deriv γ) t.1 * (ψ t.1).re) • F (x, ι t) +
          (curveSpeed (deriv γ) t.1 * (ψ t.1).im) • F₂ (x, ι t)) =
        fun t : Set.Icc a b ↦ F (x, ι_amb t.1) * (curveSpeed (deriv γ) t.1 : ℂ) * ψ t.1 from
          funext fun t ↦ by
            simp only [F₂, ι, Complex.real_smul, Complex.ofReal_mul]
            calc _ = F (x, ι_amb t.1) * (curveSpeed (deriv γ) t.1 : ℂ) *
                ((ψ t.1).re + (ψ t.1).im * Complex.I) := by ring
              _ = _ := by rw [Complex.re_add_im],
      integral_subtype_comap measurableSet_Icc
        (fun t ↦ F (x, ι_amb t) * (curveSpeed (deriv γ) t : ℂ) * ψ t),
      ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hab]
  refine ⟨(hu₁.add hu₂).congr heq, fun x hx ↦ ?_⟩
  have hF2 : ContDiffOn ℝ 2 F W := hF.of_le (by simp)
  have hΔ₁ := real_weight_layer_pde (k := k) hι hg₁ hW hF2 (hUW' x hx) fun t ↦ by
    linear_combination hPDE x hx t.1 t.2
  have hΔ₂ := real_weight_layer_pde (k := k) hι hg₂ hW (hF₂.of_le (by simp)) (hUW' x hx)
    fun t ↦ by
      have hsm : Δ (fun z ↦ F₂ (z, ι t)) x = Complex.I * Δ (fun z ↦ F (z, ι t)) x := by
        change Δ (Complex.I • fun z ↦ F (z, ι t)) x = Complex.I • Δ (fun z ↦ F (z, ι t)) x
        exact laplacian_smul Complex.I ((hF2.contDiffAt (hW.mem_nhds (hUW' x hx t))).comp x
          (contDiffAt_id.prodMk contDiffAt_const))
      rw [hsm, show Δ (fun z ↦ F (z, ι t)) x = -(k : ℂ) ^ 2 * F (x, ι t) by
        linear_combination hPDE x hx t.1 t.2]; simp [F₂]; ring
  rw [(laplacian_congr_nhds (Filter.eventually_of_mem (hU_open.mem_nhds hx) heq)).eq_of_nhds,
    show (fun x ↦ u₁ x + u₂ x) = u₁ + u₂ from rfl,
    ((hu₁.contDiffAt (hU_open.mem_nhds hx)).of_le (by simp)).laplacian_add
      ((hu₂.contDiffAt (hU_open.mem_nhds hx)).of_le (by simp)), hΔ₁, hΔ₂, heq x hx]; ring

private lemma singleLayer_smooth_and_pde {k a b : ℝ} (hab : a ≤ b) (hk : 0 < k)
    {γ : ℝ → E₂} (hγ : ContinuousOn γ (Set.Icc a b))
    (hspeed : ContinuousOn (curveSpeed (deriv γ)) (Set.Icc a b))
    {ψ : ℝ → ℂ} (hψ : IntervalIntegrable ψ volume a b) :
    ContDiffOn ℝ ∞ (helmholtzSingleLayerPotential k γ a b ψ) {x | x ∉ γ '' Set.Icc a b} ∧
      ∀ x ∈ {x : E₂ | x ∉ γ '' Set.Icc a b}, Δ (helmholtzSingleLayerPotential k γ a b ψ) x +
        (k : ℂ) ^ 2 * helmholtzSingleLayerPotential k γ a b ψ x = 0 :=
  compact_param_layer_smooth_and_pde (F := fun p : E₂ × E₂ ↦ helmholtzSingleKernel k p.1 p.2)
    hab hγ hspeed hψ hγ (isClosed_eq continuous_fst continuous_snd).isOpen_compl
    (contDiffOn_helmholtzSingleKernel hk) (fun _ hx t ht hxy ↦ hx ⟨t, ht, hxy.symm⟩)
    (fun _ hx t ht ↦ laplacian_helmholtzSingleKernel_add_sq_eq_zero hk fun hxy ↦
      hx ⟨t, ht, hxy.symm⟩)

private lemma doubleLayer_smooth_and_pde {k a b : ℝ} (hab : a ≤ b) (hk : 0 < k)
    {γ ν : ℝ → E₂} (hγ : ContinuousOn γ (Set.Icc a b))
    (hspeed : ContinuousOn (curveSpeed (deriv γ)) (Set.Icc a b))
    (hν : ContinuousOn ν (Set.Icc a b)) {ψ : ℝ → ℂ} (hψ : IntervalIntegrable ψ volume a b) :
    ContDiffOn ℝ ∞ (helmholtzDoubleLayerPotential k γ ν a b ψ) {x | x ∉ γ '' Set.Icc a b} ∧
      ∀ x ∈ {x : E₂ | x ∉ γ '' Set.Icc a b}, Δ (helmholtzDoubleLayerPotential k γ ν a b ψ) x +
        (k : ℂ) ^ 2 * helmholtzDoubleLayerPotential k γ ν a b ψ x = 0 :=
  compact_param_layer_smooth_and_pde
    (F := fun p : E₂ × E₂ × E₂ ↦ helmholtzDoubleKernel k p.1 p.2.1 p.2.2)
    hab hγ hspeed hψ (hγ.prodMk hν)
    (isClosed_eq continuous_fst (continuous_fst.comp continuous_snd)).isOpen_compl
    (contDiffOn_helmholtzDoubleKernel hk) (fun _ hx t ht hxy ↦ hx ⟨t, ht, hxy.symm⟩)
    (fun _ hx t ht ↦ laplacian_helmholtzDoubleKernel_add_sq_eq_zero hk fun hxy ↦
      hx ⟨t, ht, hxy.symm⟩)

theorem contDiffOn_helmholtzSingleLayerPotential {k a b : ℝ} (hab : a ≤ b) (hk : 0 < k)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContinuousOn γ (Set.Icc a b))
    (hspeed : ContinuousOn (curveSpeed (deriv γ)) (Set.Icc a b))
    {ψ : ℝ → ℂ} (hψ : IntervalIntegrable ψ volume a b) :
    ContDiffOn ℝ ∞ (helmholtzSingleLayerPotential k γ a b ψ) {x | x ∉ γ '' Set.Icc a b} :=
  (singleLayer_smooth_and_pde hab hk hγ hspeed hψ).1

theorem laplacian_helmholtzSingleLayerPotential_add_sq_eq_zero {k a b : ℝ} (hab : a ≤ b)
    (hk : 0 < k) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContinuousOn γ (Set.Icc a b))
    (hspeed : ContinuousOn (curveSpeed (deriv γ)) (Set.Icc a b))
    {ψ : ℝ → ℂ} (hψ : IntervalIntegrable ψ volume a b)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ γ '' Set.Icc a b) :
    Δ (helmholtzSingleLayerPotential k γ a b ψ) x +
      (k : ℂ) ^ 2 * helmholtzSingleLayerPotential k γ a b ψ x = 0 :=
  (singleLayer_smooth_and_pde hab hk hγ hspeed hψ).2 x hx

theorem contDiffOn_helmholtzDoubleLayerPotential {k a b : ℝ} (hab : a ≤ b) (hk : 0 < k)
    {γ ν : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContinuousOn γ (Set.Icc a b))
    (hspeed : ContinuousOn (curveSpeed (deriv γ)) (Set.Icc a b))
    (hν : ContinuousOn ν (Set.Icc a b)) {ψ : ℝ → ℂ} (hψ : IntervalIntegrable ψ volume a b) :
    ContDiffOn ℝ ∞ (helmholtzDoubleLayerPotential k γ ν a b ψ) {x | x ∉ γ '' Set.Icc a b} :=
  (doubleLayer_smooth_and_pde hab hk hγ hspeed hν hψ).1

theorem laplacian_helmholtzDoubleLayerPotential_add_sq_eq_zero {k a b : ℝ} (hab : a ≤ b)
    (hk : 0 < k) {γ ν : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContinuousOn γ (Set.Icc a b))
    (hspeed : ContinuousOn (curveSpeed (deriv γ)) (Set.Icc a b))
    (hν : ContinuousOn ν (Set.Icc a b)) {ψ : ℝ → ℂ} (hψ : IntervalIntegrable ψ volume a b)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ γ '' Set.Icc a b) :
    Δ (helmholtzDoubleLayerPotential k γ ν a b ψ) x +
      (k : ℂ) ^ 2 * helmholtzDoubleLayerPotential k γ ν a b ψ x = 0 :=
  (doubleLayer_smooth_and_pde hab hk hγ hspeed hν hψ).2 x hx

end LayerPotentials

/-! ### Section 4: Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete off-diagonal witness verifying nonvanishing, PDEs, and Colton--Kress splittings. -/
theorem exists_helmholtzKernel_offDiag_witness :
    ∃ (k : ℝ) (x y νy : EuclideanSpace ℝ (Fin 2)), 0 < k ∧ x ≠ y ∧
      helmholtzSingleKernel k x y ≠ 0 ∧
      Δ (fun z ↦ helmholtzSingleKernel k z y) x + (k : ℂ) ^ 2 * helmholtzSingleKernel k x y = 0 ∧
      Δ (fun z ↦ helmholtzDoubleKernel k z y νy) x +
        (k : ℂ) ^ 2 * helmholtzDoubleKernel k x y νy = 0 ∧
      helmholtzSingleKernel k x y = helmholtzSingleLogFactor k x y * (Real.log (‖x - y‖ ^ 2) : ℂ) +
        helmholtzSingleSmoothPart k x y ∧
      helmholtzDoubleKernel k x y νy = (doubleLayerKernel x y νy : ℂ) +
        helmholtzDoubleLogFactor k x y νy * (Real.log (‖x - y‖ ^ 2) : ℂ) +
        helmholtzDoubleSmoothPart k x y νy := by
  have hne : (!₂[(1 : ℝ), 0] : E₂) ≠ 0 := fun h0 ↦ by
    simpa using congrArg (fun v : E₂ ↦ v 0) h0
  exact ⟨1, !₂[1, 0], 0, !₂[1, 0], zero_lt_one, hne, helmholtzSingleKernel_ne_zero zero_lt_one hne,
    laplacian_helmholtzSingleKernel_add_sq_eq_zero zero_lt_one hne,
    laplacian_helmholtzDoubleKernel_add_sq_eq_zero zero_lt_one hne,
    helmholtzSingleKernel_eq_coltonKress zero_lt_one hne,
    helmholtzDoubleKernel_eq_coltonKress zero_lt_one hne⟩

private lemma hasDerivAt_unitCircleCurve (t : ℝ) : HasDerivAt unitCircleCurve
    (!₂[-(2 * Real.pi) * Real.sin (2 * Real.pi * t),
      2 * Real.pi * Real.cos (2 * Real.pi * t)]) t := by
  let e : (Fin 2 → ℝ) ≃L[ℝ] E₂ := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
  have hmul : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hcos : HasDerivAt (fun s ↦ Real.cos (2 * Real.pi * s))
      (-(2 * Real.pi) * Real.sin (2 * Real.pi * t)) t :=
    ((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t hmul).congr_deriv (by ring)
  have hsin : HasDerivAt (fun s ↦ Real.sin (2 * Real.pi * s))
      (2 * Real.pi * Real.cos (2 * Real.pi * t)) t :=
    ((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t hmul).congr_deriv (by ring)
  have hpi : HasDerivAt (fun s (i : Fin 2) ↦
      ![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s)] i)
      ![-(2 * Real.pi) * Real.sin (2 * Real.pi * t),
        2 * Real.pi * Real.cos (2 * Real.pi * t)] t :=
    hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;> [exact hcos; exact hsin]
  exact (e.hasFDerivAt.comp_hasDerivAt t hpi).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

private lemma norm_unitCircleCurve (t : ℝ) : ‖unitCircleCurve t‖ = 1 := by
  have hsq : ‖unitCircleCurve t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [unitCircleCurve_apply_zero, unitCircleCurve_apply_one, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (unitCircleCurve t)]

private lemma curveSpeed_deriv_unitCircleCurve (t : ℝ) :
    curveSpeed (deriv unitCircleCurve) t = 2 * Real.pi := by
  rw [curveSpeed_apply, (hasDerivAt_unitCircleCurve t).deriv]
  have hsq : ‖(!₂[-(2 * Real.pi) * Real.sin (2 * Real.pi * t),
      2 * Real.pi * Real.cos (2 * Real.pi * t)] : E₂)‖ ^ 2 = (2 * Real.pi) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    calc _ = (2 * Real.pi) ^ 2 *
            (Real.sin (2 * Real.pi * t) ^ 2 + Real.cos (2 * Real.pi * t) ^ 2) := by ring
      _ = (2 * Real.pi) ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  nlinarith [norm_nonneg (!₂[-(2 * Real.pi) * Real.sin (2 * Real.pi * t),
    2 * Real.pi * Real.cos (2 * Real.pi * t)] : E₂), Real.pi_pos]

private lemma outerUnitNormalParam_deriv_unitCircleCurve (t : ℝ) :
    outerUnitNormalParam (deriv unitCircleCurve) t = unitCircleCurve t := by
  rw [outerUnitNormalParam_apply, (hasDerivAt_unitCircleCurve t).deriv,
    show ‖(!₂[-(2 * Real.pi) * Real.sin (2 * Real.pi * t),
      2 * Real.pi * Real.cos (2 * Real.pi * t)] : E₂)‖ = 2 * Real.pi from by
      simpa [curveSpeed_apply, (hasDerivAt_unitCircleCurve t).deriv] using
        curveSpeed_deriv_unitCircleCurve t]
  ext i; fin_cases i <;> simp <;> field_simp [Real.pi_ne_zero]

/-- Smooth closed-curve witness on `unitCircleCurve` (`[0, 1]`, `k = 1`, `ψ = 1`). -/
theorem exists_unitCircle_helmholtzLayerPotential_witness :
    let ν := outerUnitNormalParam (deriv unitCircleCurve)
    let ψ : ℝ → ℂ := fun _ ↦ 1
    let U := {x : EuclideanSpace ℝ (Fin 2) | x ∉ unitCircleCurve '' Set.Icc 0 1}
    (!₂[(2 : ℝ), 0] ∈ U ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ U) ∧
      ContDiffOn ℝ ∞ (helmholtzSingleLayerPotential 1 unitCircleCurve 0 1 ψ) U ∧
      ContDiffOn ℝ ∞ (helmholtzDoubleLayerPotential 1 unitCircleCurve ν 0 1 ψ) U ∧
      (Δ (helmholtzSingleLayerPotential 1 unitCircleCurve 0 1 ψ) !₂[(2 : ℝ), 0] +
        (1 : ℂ) ^ 2 * helmholtzSingleLayerPotential 1 unitCircleCurve 0 1 ψ !₂[(2 : ℝ), 0] = 0) ∧
      (Δ (helmholtzSingleLayerPotential 1 unitCircleCurve 0 1 ψ) 0 +
        (1 : ℂ) ^ 2 * helmholtzSingleLayerPotential 1 unitCircleCurve 0 1 ψ 0 = 0) ∧
      (Δ (helmholtzDoubleLayerPotential 1 unitCircleCurve ν 0 1 ψ) !₂[(2 : ℝ), 0] + (1 : ℂ) ^ 2 *
        helmholtzDoubleLayerPotential 1 unitCircleCurve ν 0 1 ψ !₂[(2 : ℝ), 0] = 0) ∧
      (Δ (helmholtzDoubleLayerPotential 1 unitCircleCurve ν 0 1 ψ) 0 +
        (1 : ℂ) ^ 2 * helmholtzDoubleLayerPotential 1 unitCircleCurve ν 0 1 ψ 0 = 0) ∧
      helmholtzSingleLayerPotential 1 unitCircleCurve 0 1 ψ 0 ≠ 0 ∧
      helmholtzDoubleLayerPotential 1 unitCircleCurve ν 0 1 ψ 0 ≠ 0 := by
  intro ν ψ U
  have hγ := isClosedCurve_unitCircleCurve.continuousOn
  have hspeed : ContinuousOn (curveSpeed (deriv unitCircleCurve)) (Set.Icc 0 1) :=
    continuousOn_const.congr fun t _ ↦ curveSpeed_deriv_unitCircleCurve t
  have hν : ContinuousOn ν (Set.Icc 0 1) :=
    hγ.congr fun t _ ↦ outerUnitNormalParam_deriv_unitCircleCurve t
  have hψ : IntervalIntegrable ψ volume 0 1 := intervalIntegrable_const
  have hx2 : (!₂[(2 : ℝ), 0] : E₂) ∈ U := by
    rintro ⟨t, _, ht⟩; have hn := congrArg norm ht; rw [norm_unitCircleCurve] at hn
    have hsq : ‖(!₂[(2 : ℝ), 0] : E₂)‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (!₂[(2 : ℝ), 0] : E₂)]
  have hx0 : (0 : E₂) ∈ U := by
    rintro ⟨t, _, ht⟩; have hn := congrArg norm ht
    rw [norm_unitCircleCurve, norm_zero] at hn; norm_num at hn
  have hs_ne : helmholtzSingleLayerPotential 1 unitCircleCurve 0 1 ψ 0 ≠ 0 := by
    rw [helmholtzSingleLayerPotential_apply, intervalIntegral.integral_congr fun t _ ↦ by
      rw [helmholtzSingleKernel_def, zero_sub, norm_neg, norm_unitCircleCurve, mul_one,
        curveSpeed_deriv_unitCircleCurve], intervalIntegral.integral_const, sub_zero, one_smul]
    simp [Complex.I_ne_zero, Complex.hankelH1Int_ne_zero 0 one_pos, Real.pi_ne_zero]
  have hd_ne : helmholtzDoubleLayerPotential 1 unitCircleCurve ν 0 1 ψ 0 ≠ 0 := by
    rw [helmholtzDoubleLayerPotential_apply, intervalIntegral.integral_congr fun t _ ↦ by
      have hinn : inner ℝ (0 - unitCircleCurve t) (unitCircleCurve t) = -1 := by
        rw [zero_sub, inner_neg_left, real_inner_self_eq_norm_sq, norm_unitCircleCurve, one_pow]
      rw [helmholtzDoubleKernel_def,
        show ν t = unitCircleCurve t from outerUnitNormalParam_deriv_unitCircleCurve t, hinn,
        zero_sub, norm_neg, norm_unitCircleCurve, mul_one, curveSpeed_deriv_unitCircleCurve]]
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
    simp [Complex.I_ne_zero, Complex.hankelH1Int_ne_zero 1 one_pos, Real.pi_ne_zero]
  exact ⟨⟨hx2, hx0⟩, contDiffOn_helmholtzSingleLayerPotential zero_le_one zero_lt_one hγ hspeed hψ,
    contDiffOn_helmholtzDoubleLayerPotential zero_le_one zero_lt_one hγ hspeed hν hψ,
    laplacian_helmholtzSingleLayerPotential_add_sq_eq_zero zero_le_one zero_lt_one hγ hspeed hψ hx2,
    laplacian_helmholtzSingleLayerPotential_add_sq_eq_zero zero_le_one zero_lt_one hγ hspeed hψ hx0,
    laplacian_helmholtzDoubleLayerPotential_add_sq_eq_zero zero_le_one zero_lt_one hγ hspeed hν hψ
      hx2,
    laplacian_helmholtzDoubleLayerPotential_add_sq_eq_zero zero_le_one zero_lt_one hγ hspeed hν hψ
      hx0, hs_ne, hd_ne⟩

end Witnesses

end BoundaryElement

end
