module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.MultiplierKernel
public import PaperLib.Analysis.StokesOseenExterior.SpatialOperators

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.LaplacianResolvent
import TauCeti.Analysis.Fourier.L2Multiplier

/-!
# Whole-Space 3D Scalar Resolvent, Harmonic Liouville, and Stokes Resolvent in $L^q(\mathbb{R}^3)$

Provides the $\lambda$-uniform ($\mathrm{Re}\,\lambda > 0$) $L^q(\mathbb{R}^3)$ ($1 < q < \infty$)
theory for:
1. The scalar resolvent $(\lambda - \Delta) v = f$ (existence, weak derivatives, uniqueness,
   $L^q$–$L^r$ compatibility, and a priori estimate).
2. The harmonic $L^q(\mathbb{R}^3)$ Liouville theorem ($\Delta h = 0$ distributionally $\implies$
   $h = 0$ a.e.).
3. The whole-space 3D Stokes resolvent $(\lambda - \Delta) u + \nabla p = F$,
   $\mathrm{div}\,u = g = \mathrm{div}\,G$ (existence, uniqueness, and $\lambda$-uniform
   $L^q(\mathbb{R}^3)$ a priori estimate).
-/
public section
noncomputable section
namespace TauCeti.PDE
open _root_.MeasureTheory Metric Set Filter TopologicalSpace ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace SchwartzMap FourierTransform
  Laplacian LineDeriv

/-! ### Section 1: Rescaled 3D Symbols and Scalar Resolvent CLMs -/

section RescaledSymbols

/-- Rescaled spectral parameter $\lambda_{\mathrm{sc}} = \lambda / (4\pi^2)$ matching
$\widehat{\Delta u}(\xi) = -4\pi^2 \|\xi\|^2 \widehat u(\xi)$. -/
def lamScaled (lam : ℂ) : ℂ := lam / ((4 * Real.pi ^ 2 : ℝ) : ℂ)

lemma re_lamScaled_pos {lam : ℂ} (hlam : 0 < lam.re) : 0 < (lamScaled lam).re := by
  have hc : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
  rw [lamScaled, Complex.div_ofReal_re]
  exact div_pos hlam hc

lemma norm_lamScaled (lam : ℂ) : ‖lamScaled lam‖ = ‖lam‖ / (4 * Real.pi ^ 2) := by
  rw [lamScaled, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

lemma lam_add_four_pi_sq_ne_zero {lam : ℂ} (hlam : 0 < lam.re) (ξ : Euclid3) :
    lam + ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
  intro h
  have hre : (lam + ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)).re = 0 := by rw [h]; simp
  rw [Complex.add_re, Complex.ofReal_re] at hre
  have : 0 ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
  linarith

/-- Rescaled scalar resolvent multiplier $\lambda / (\lambda + 4\pi^2 \|\xi\|^2)$. -/
def resLamSym (lam : ℂ) (ξ : Euclid3) : ℂ :=
  lam / (lam + ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ))

/-- Scalar resolvent multiplier $1 / (\lambda + 4\pi^2 \|\xi\|^2)$. -/
def resBaseSym (lam : ℂ) (ξ : Euclid3) : ℂ :=
  1 / (lam + ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ))

/-- Gradient resolvent multiplier $2\pi i \xi_k / (\lambda + 4\pi^2 \|\xi\|^2)$. -/
def resGradSym (lam : ℂ) (k : Fin 3) (ξ : Euclid3) : ℂ :=
  (2 * Real.pi * Complex.I * (ξ k : ℂ)) / (lam + ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ))

/-- Hessian resolvent multiplier $-4\pi^2 \xi_k \xi_l / (\lambda + 4\pi^2 \|\xi\|^2)$. -/
def resHessSym (lam : ℂ) (k l : Fin 3) (ξ : Euclid3) : ℂ :=
  (-((4 * Real.pi ^ 2 : ℝ) : ℂ) * (ξ k : ℂ) * (ξ l : ℂ)) /
    (lam + ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ))

/-- 3D Riesz–Hessian multiplier $\xi_k \xi_l / \|\xi\|^2$. -/
def rieszHessSym (k l : Fin 3) (ξ : Euclid3) : ℂ :=
  ((ξ k : ℂ) * (ξ l : ℂ)) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)

@[simp] lemma lamScaled_zero : lamScaled 0 = 0 := by simp [lamScaled]

@[simp] lemma rieszHessSym_zero (k l : Fin 3) : rieszHessSym k l 0 = 0 := by
  simp [rieszHessSym]

lemma rieszHessSym_apply (k l : Fin 3) (ξ : Euclid3) :
    rieszHessSym k l ξ = ((ξ k : ℂ) * (ξ l : ℂ)) / ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by rfl

private lemma resLamSym_eq_scaled (lam : ℂ) :
    resLamSym lam = fun ξ : Euclid3 ↦
      lamScaled lam / (lamScaled lam + ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
  ext ξ; simp only [resLamSym, lamScaled]
  have hc : ((4 * Real.pi ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (4 * Real.pi ^ 2 : ℝ) ≠ 0)
  rw [Complex.ofReal_mul]; field_simp [hc]

private lemma resBaseSym_eq_smul (lam : ℂ) (hlam : lam ≠ 0) :
    resBaseSym lam = lam⁻¹ • resLamSym lam := by
  ext ξ; simp only [resBaseSym, resLamSym, Pi.smul_apply, smul_eq_mul]
  field_simp [hlam]

private lemma resGradSym_eq_smul (lam : ℂ) (k : Fin 3) :
    resGradSym lam k =
      (Complex.I / ((2 * Real.pi : ℝ) : ℂ)) •
        fun ξ : Euclid3 ↦ (ξ k : ℂ) / (lamScaled lam + ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
  ext ξ; simp only [resGradSym, lamScaled, Pi.smul_apply, smul_eq_mul]
  have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Complex.ofReal_mul]; push_cast; field_simp [hpi]; ring

private lemma resHessSym_eq_neg_scaled (lam : ℂ) (k l : Fin 3) :
    resHessSym lam k l =
      (-1 : ℂ) • fun ξ : Euclid3 ↦
        ((ξ k : ℂ) * (ξ l : ℂ)) / (lamScaled lam + ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
  ext ξ; simp only [resHessSym, lamScaled, Pi.smul_apply, smul_eq_mul]
  have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Complex.ofReal_mul]; push_cast; field_simp [hpi]

private lemma finrank_euclid3_lt : Module.finrank ℝ Euclid3 < 2 * 2 := by
  rw [finrank_euclideanSpace_fin]; norm_num

private lemma ofReal_q_gt_one {q : ℝ} (hq : 1 < q) : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
  rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hq

/-- Uniform order-$2$ Mihlin bound for `resLamSym`. -/
private theorem mihlin_resLamSym : ∃ A : ℝ≥0, ∀ (lam : ℂ), 0 < lam.re →
    ContDiff ℝ ∞ (resLamSym lam) ∧
    ∀ k ≤ 2, ∀ ξ : Euclid3, ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (resLamSym lam) ξ‖ ≤ A / ‖ξ‖ ^ k := by
  obtain ⟨A, hA⟩ := exists_mihlin_resolvent_lam_div_euclid3
  exact ⟨A, fun lam hlam ↦ by
    rw [resLamSym_eq_scaled]; exact hA (lamScaled lam) (re_lamScaled_pos hlam)⟩

/-- Uniform order-$2$ Mihlin bound for `resBaseSym` (scaling as $\|\lambda\|^{-1}$). -/
private theorem mihlin_resBaseSym : ∃ A : ℝ≥0, ∀ (lam : ℂ), 0 < lam.re →
    ContDiff ℝ ∞ (resBaseSym lam) ∧
    ∀ k ≤ 2, ∀ ξ : Euclid3, ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (resBaseSym lam) ξ‖ ≤
        (A / Real.toNNReal ‖lam‖ : ℝ≥0) / ‖ξ‖ ^ k := by
  obtain ⟨A, hA⟩ := mihlin_resLamSym
  refine ⟨A, fun lam hlam ↦ ?_⟩
  have hlam0 : lam ≠ 0 := fun h ↦ by simp [h] at hlam
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
  obtain ⟨hcd, hbd⟩ := hA lam hlam
  refine ⟨by rw [resBaseSym_eq_smul lam hlam0]; exact contDiff_const.smul hcd,
    fun k hk ξ hξ ↦ ?_⟩
  rw [resBaseSym_eq_smul lam hlam0,
    iteratedFDeriv_const_smul_apply ((hcd.of_le (by exact_mod_cast le_top)).contDiffAt),
    norm_smul, norm_inv]
  calc ‖lam‖⁻¹ * ‖iteratedFDeriv ℝ k (resLamSym lam) ξ‖
      ≤ ‖lam‖⁻¹ * (A / ‖ξ‖ ^ k) :=
        mul_le_mul_of_nonneg_left (hbd k hk ξ hξ) (by positivity)
    _ = ((A / Real.toNNReal ‖lam‖ : ℝ≥0) : ℝ) / ‖ξ‖ ^ k := by
        simp only [NNReal.coe_div, Real.coe_toNNReal _ hlam_pos.le]; ring

/-- Uniform order-$2$ Mihlin bound for `resGradSym` (scaling as $\|\lambda\|^{-1/2}$). -/
private theorem mihlin_resGradSym :
    ∃ A : ℝ≥0, ∀ (lam : ℂ), 0 < lam.re → ∀ (i : Fin 3),
    ContDiff ℝ ∞ (resGradSym lam i) ∧
    ∀ k ≤ 2, ∀ ξ : Euclid3, ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (resGradSym lam i) ξ‖ ≤
        (A / Real.toNNReal (Real.sqrt ‖lam‖) : ℝ≥0) / ‖ξ‖ ^ k := by
  obtain ⟨A, hA⟩ := exists_mihlin_resolvent_grad_euclid3
  refine ⟨A, fun lam hlam i ↦ ?_⟩
  obtain ⟨hcd, hbd⟩ := hA (lamScaled lam) (re_lamScaled_pos hlam) i
  refine ⟨by rw [resGradSym_eq_smul lam i]; exact contDiff_const.smul hcd,
    fun k hk ξ hξ ↦ ?_⟩
  rw [resGradSym_eq_smul lam i,
    iteratedFDeriv_const_smul_apply ((hcd.of_le (by exact_mod_cast le_top)).contDiffAt),
    norm_smul, norm_div, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hsq : Real.sqrt ‖lamScaled lam‖ = Real.sqrt ‖lam‖ / (2 * Real.pi) := by
    rw [norm_lamScaled, Real.sqrt_div (norm_nonneg lam),
      show (4 * Real.pi ^ 2 : ℝ) = (2 * Real.pi) ^ 2 by ring,
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  calc 1 / (2 * Real.pi) * ‖iteratedFDeriv ℝ k
        (fun ξ : Euclid3 ↦ (ξ i : ℂ) / (lamScaled lam + ((‖ξ‖ ^ 2 : ℝ) : ℂ))) ξ‖
      ≤ 1 / (2 * Real.pi) * ((A / Real.sqrt ‖lamScaled lam‖) / ‖ξ‖ ^ k) :=
        mul_le_mul_of_nonneg_left (hbd k hk ξ hξ) (by positivity)
    _ = ((A / Real.toNNReal (Real.sqrt ‖lam‖) : ℝ≥0) : ℝ) / ‖ξ‖ ^ k := by
        rw [hsq, NNReal.coe_div, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        field_simp [hpi]

/-- Uniform order-$2$ Mihlin bound for `resHessSym`. -/
private theorem mihlin_resHessSym :
    ∃ A : ℝ≥0, ∀ (lam : ℂ), 0 < lam.re → ∀ (i j : Fin 3),
    ContDiff ℝ ∞ (resHessSym lam i j) ∧
    ∀ k ≤ 2, ∀ ξ : Euclid3, ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (resHessSym lam i j) ξ‖ ≤ A / ‖ξ‖ ^ k := by
  obtain ⟨A, hA⟩ := exists_mihlin_resolvent_hessian_euclid3
  refine ⟨A, fun lam hlam i j ↦ ?_⟩
  obtain ⟨hcd, hbd⟩ := hA (lamScaled lam) (re_lamScaled_pos hlam) i j
  refine ⟨by rw [resHessSym_eq_neg_scaled]; exact contDiff_const.smul hcd,
    fun k hk ξ hξ ↦ ?_⟩
  rw [resHessSym_eq_neg_scaled,
    iteratedFDeriv_const_smul_apply ((hcd.of_le (by exact_mod_cast le_top)).contDiffAt),
    norm_smul, norm_neg, norm_one, one_mul]
  exact hbd k hk ξ hξ

theorem memLp_top_resBaseSym {lam : ℂ} (hlam : 0 < lam.re) :
    MemLp (resBaseSym lam) (∞ : ℝ≥0∞) (volume : Measure Euclid3) := by
  obtain ⟨A, hA⟩ := mihlin_resBaseSym
  obtain ⟨hcd, hbd⟩ := hA lam hlam
  exact memLp_top_of_contDiffOn_compl_zero hcd.contDiffOn
    (A := (A / Real.toNNReal ‖lam‖ : ℝ≥0))
    fun ξ hξ ↦ by simpa using hbd 0 (by omega) ξ hξ

theorem memLp_top_resGradSym {lam : ℂ} (hlam : 0 < lam.re) (i : Fin 3) :
    MemLp (resGradSym lam i) (∞ : ℝ≥0∞) (volume : Measure Euclid3) := by
  obtain ⟨A, hA⟩ := mihlin_resGradSym
  obtain ⟨hcd, hbd⟩ := hA lam hlam i
  exact memLp_top_of_contDiffOn_compl_zero hcd.contDiffOn
    (A := (A / Real.toNNReal (Real.sqrt ‖lam‖) : ℝ≥0))
    fun ξ hξ ↦ by simpa using hbd 0 (by omega) ξ hξ

theorem memLp_top_resHessSym {lam : ℂ} (hlam : 0 < lam.re) (i j : Fin 3) :
    MemLp (resHessSym lam i j) (∞ : ℝ≥0∞) (volume : Measure Euclid3) := by
  obtain ⟨A, hA⟩ := mihlin_resHessSym
  obtain ⟨hcd, hbd⟩ := hA lam hlam i j
  exact memLp_top_of_contDiffOn_compl_zero hcd.contDiffOn (A := A)
    fun ξ hξ ↦ by simpa using hbd 0 (by omega) ξ hξ

theorem memLp_top_rieszHessSym (i j : Fin 3) :
    MemLp (rieszHessSym i j) (∞ : ℝ≥0∞) (volume : Measure Euclid3) := by
  obtain ⟨A, hA⟩ := exists_mihlin_riesz_hessian_euclid3
  obtain ⟨hcd, hbd⟩ := hA i j
  exact memLp_top_of_contDiffOn_compl_zero hcd (A := A)
    fun ξ hξ ↦ by
      have h0 := hbd 0 (by omega) ξ hξ
      simpa [rieszHessSym, norm_iteratedFDeriv_zero] using h0

/-- Whole-space scalar resolvent $R_{\mathbb{R}^3}(\lambda) = (\lambda - \Delta)^{-1}$ on
$L^p(\mathbb{R}^3; \mathbb{C})$ ($1 < p < \infty$). -/
def wholeSpaceResBase {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {lam : ℂ} (hlam : 0 < lam.re) :
    Lp ℂ p (volume : Measure Euclid3) →L[ℂ] Lp ℂ p (volume : Measure Euclid3) :=
  let hm := mihlin_resBaseSym
  let h := hm.choose_spec lam hlam
  let htop := memLp_top_resBaseSym hlam
  mihlinMultiplierCLM (V := Euclid3) (F := ℂ) finrank_euclid3_lt hp hp_top
    h.1.contDiffOn (A := hm.choose / Real.toNNReal ‖lam‖) h.2
    (htop.toLp (resBaseSym lam)) htop.coeFn_toLp

/-- Whole-space scalar resolvent gradient $\partial_k (\lambda - \Delta)^{-1}$ on
$L^p(\mathbb{R}^3; \mathbb{C})$ ($1 < p < \infty$). -/
def wholeSpaceResGrad {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {lam : ℂ} (hlam : 0 < lam.re) (k : Fin 3) :
    Lp ℂ p (volume : Measure Euclid3) →L[ℂ] Lp ℂ p (volume : Measure Euclid3) :=
  let hm := mihlin_resGradSym
  let h := hm.choose_spec lam hlam k
  let htop := memLp_top_resGradSym hlam k
  mihlinMultiplierCLM (V := Euclid3) (F := ℂ) finrank_euclid3_lt hp hp_top
    h.1.contDiffOn (A := hm.choose / Real.toNNReal (Real.sqrt ‖lam‖)) h.2
    (htop.toLp (resGradSym lam k)) htop.coeFn_toLp

/-- Whole-space scalar resolvent Hessian $\partial_k \partial_l (\lambda - \Delta)^{-1}$ on
$L^p(\mathbb{R}^3; \mathbb{C})$ ($1 < p < \infty$). -/
def wholeSpaceResHess {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {lam : ℂ} (hlam : 0 < lam.re) (k l : Fin 3) :
    Lp ℂ p (volume : Measure Euclid3) →L[ℂ] Lp ℂ p (volume : Measure Euclid3) :=
  let hm := mihlin_resHessSym
  let h := hm.choose_spec lam hlam k l
  let htop := memLp_top_resHessSym hlam k l
  mihlinMultiplierCLM (V := Euclid3) (F := ℂ) finrank_euclid3_lt hp hp_top
    h.1.contDiffOn (A := hm.choose) h.2
    (htop.toLp (resHessSym lam k l)) htop.coeFn_toLp

/-- Whole-space 3D Riesz–Hessian multiplier with symbol $\xi_k \xi_l / \|\xi\|^2$
on $L^p(\mathbb{R}^3; \mathbb{C})$ ($1 < p < \infty$). -/
def wholeSpaceRieszHess {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (k l : Fin 3) :
    Lp ℂ p (volume : Measure Euclid3) →L[ℂ] Lp ℂ p (volume : Measure Euclid3) :=
  let hm := exists_mihlin_riesz_hessian_euclid3
  let h := hm.choose_spec k l
  let htop := memLp_top_rieszHessSym k l
  mihlinMultiplierCLM (V := Euclid3) (F := ℂ) finrank_euclid3_lt hp hp_top
    h.1 (A := hm.choose) h.2 (htop.toLp (rieszHessSym k l)) htop.coeFn_toLp

lemma wholeSpaceResBase_schwartz {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {lam : ℂ} (hlam : 0 < lam.re) (φ : 𝓢(Euclid3, ℂ)) :
    wholeSpaceResBase hp hp_top hlam (φ.toLp p volume) =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ ((memLp_top_resBaseSym hlam).toLp (resBaseSym lam))
        (φ.toLp 2 volume) :=
  mihlinMultiplierCLM_apply_schwartz _ _ _ _ _ _ _ φ

lemma wholeSpaceResGrad_schwartz {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {lam : ℂ} (hlam : 0 < lam.re) (k : Fin 3)
    (φ : 𝓢(Euclid3, ℂ)) :
    wholeSpaceResGrad hp hp_top hlam k (φ.toLp p volume) =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ ((memLp_top_resGradSym hlam k).toLp (resGradSym lam k))
        (φ.toLp 2 volume) :=
  mihlinMultiplierCLM_apply_schwartz _ _ _ _ _ _ _ φ

lemma wholeSpaceResHess_schwartz {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {lam : ℂ} (hlam : 0 < lam.re) (k l : Fin 3)
    (φ : 𝓢(Euclid3, ℂ)) :
    wholeSpaceResHess hp hp_top hlam k l (φ.toLp p volume) =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ ((memLp_top_resHessSym hlam k l).toLp (resHessSym lam k l))
        (φ.toLp 2 volume) :=
  mihlinMultiplierCLM_apply_schwartz _ _ _ _ _ _ _ φ

lemma wholeSpaceRieszHess_schwartz {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (k l : Fin 3) (φ : 𝓢(Euclid3, ℂ)) :
    wholeSpaceRieszHess hp hp_top k l (φ.toLp p volume) =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ ((memLp_top_rieszHessSym k l).toLp (rieszHessSym k l))
        (φ.toLp 2 volume) :=
  mihlinMultiplierCLM_apply_schwartz _ _ _ _ _ _ _ φ

/-- Uniform-in-$\lambda$ operator norm bounds for the 3D resolvent and Riesz–Hessian CLMs. -/
theorem exists_wholeSpaceRes_opNorm_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (lam : ℂ) (hlam : 0 < lam.re),
        ‖lam‖ * ‖wholeSpaceResBase hp hp_top hlam‖ ≤ C ∧
        (∀ k : Fin 3, Real.sqrt ‖lam‖ * ‖wholeSpaceResGrad hp hp_top hlam k‖ ≤ C) ∧
        (∀ k l : Fin 3, ‖wholeSpaceResHess hp hp_top hlam k l‖ ≤ C)) ∧
      (∀ k l : Fin 3, ‖wholeSpaceRieszHess hp hp_top k l‖ ≤ C) := by
  obtain ⟨C₀, hC₀⟩ := exists_mihlinMultiplierCLM_norm_le (V := Euclid3) (F := ℂ)
    finrank_euclid3_lt hp hp_top
  obtain ⟨A_b, hA_b⟩ := mihlin_resBaseSym
  obtain ⟨A_g, hA_g⟩ := mihlin_resGradSym
  obtain ⟨A_h, hA_h⟩ := mihlin_resHessSym
  obtain ⟨A_r, hA_r⟩ := exists_mihlin_riesz_hessian_euclid3
  let C : ℝ := 1 + C₀ * (A_b + A_g + A_h + A_r)
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, fun lam hlam ↦ ⟨?_, fun k ↦ ?_, fun k l ↦ ?_⟩, fun k l ↦ ?_⟩
  · have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hlam
    obtain ⟨T, hT, _⟩ := hC₀ (hA_b lam hlam).1.contDiffOn (hA_b lam hlam).2
      ((memLp_top_resBaseSym hlam).toLp (resBaseSym lam)) (memLp_top_resBaseSym hlam).coeFn_toLp
    have hEq : wholeSpaceResBase hp hp_top hlam = T :=
      lpMultiplierCLM_eq_of_schwartz_ae hp_top _ (wholeSpaceResBase_schwartz hp hp_top hlam) hT.2.2
    rw [hEq]
    have hb : ‖T‖ ≤ (C₀ : ℝ) * ((A_b : ℝ) / ‖lam‖) := by
      simpa [NNReal.coe_div, Real.coe_toNNReal _ hlam_pos.le] using hT.1
    calc ‖lam‖ * ‖T‖ ≤ ‖lam‖ * ((C₀ : ℝ) * ((A_b : ℝ) / ‖lam‖)) :=
          mul_le_mul_of_nonneg_left hb hlam_pos.le
      _ = (C₀ : ℝ) * (A_b : ℝ) := by field_simp [hlam_pos.ne']
      _ ≤ C := by
        dsimp only [C]; nlinarith [C₀.coe_nonneg, A_g.coe_nonneg, A_h.coe_nonneg, A_r.coe_nonneg]
  · have hsq_pos : 0 < Real.sqrt ‖lam‖ :=
      Real.sqrt_pos.mpr (norm_pos_iff.mpr fun h ↦ by simp [h] at hlam)
    obtain ⟨T, hT, _⟩ := hC₀ (hA_g lam hlam k).1.contDiffOn (hA_g lam hlam k).2
      ((memLp_top_resGradSym hlam k).toLp (resGradSym lam k))
      (memLp_top_resGradSym hlam k).coeFn_toLp
    have hEq : wholeSpaceResGrad hp hp_top hlam k = T :=
      lpMultiplierCLM_eq_of_schwartz_ae hp_top _
        (wholeSpaceResGrad_schwartz hp hp_top hlam k) hT.2.2
    rw [hEq]
    have hb : ‖T‖ ≤ (C₀ : ℝ) * ((A_g : ℝ) / Real.sqrt ‖lam‖) := by
      simpa [NNReal.coe_div, Real.coe_toNNReal _ hsq_pos.le] using hT.1
    calc Real.sqrt ‖lam‖ * ‖T‖
        ≤ Real.sqrt ‖lam‖ * ((C₀ : ℝ) * ((A_g : ℝ) / Real.sqrt ‖lam‖)) :=
          mul_le_mul_of_nonneg_left hb hsq_pos.le
      _ = (C₀ : ℝ) * (A_g : ℝ) := by field_simp [hsq_pos.ne']
      _ ≤ C := by
        dsimp only [C]; nlinarith [C₀.coe_nonneg, A_b.coe_nonneg, A_h.coe_nonneg, A_r.coe_nonneg]
  · obtain ⟨T, hT, _⟩ := hC₀ (hA_h lam hlam k l).1.contDiffOn (hA_h lam hlam k l).2
      ((memLp_top_resHessSym hlam k l).toLp (resHessSym lam k l))
      (memLp_top_resHessSym hlam k l).coeFn_toLp
    have hEq : wholeSpaceResHess hp hp_top hlam k l = T :=
      lpMultiplierCLM_eq_of_schwartz_ae hp_top _
        (wholeSpaceResHess_schwartz hp hp_top hlam k l) hT.2.2
    rw [hEq]
    exact hT.1.trans (by
      dsimp only [C]; nlinarith [C₀.coe_nonneg, A_b.coe_nonneg, A_g.coe_nonneg, A_r.coe_nonneg])
  · obtain ⟨T, hT, _⟩ := hC₀ (hA_r k l).1 (hA_r k l).2
      ((memLp_top_rieszHessSym k l).toLp (rieszHessSym k l)) (memLp_top_rieszHessSym k l).coeFn_toLp
    have hEq : wholeSpaceRieszHess hp hp_top k l = T :=
      lpMultiplierCLM_eq_of_schwartz_ae hp_top _
        (wholeSpaceRieszHess_schwartz hp hp_top k l) hT.2.2
    rw [hEq]
    exact hT.1.trans (by
      dsimp only [C]; nlinarith [C₀.coe_nonneg, A_b.coe_nonneg, A_g.coe_nonneg, A_h.coe_nonneg])

private lemma schwartz_add_mult {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {m₁ m₂ : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure Euclid3)}
    {T₁ T₂ : Lp ℂ p (volume : Measure Euclid3) →L[ℂ] Lp ℂ p (volume : Measure Euclid3)}
    (h₁ : ∀ φ : 𝓢(Euclid3, ℂ), T₁ (φ.toLp p volume) =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ m₁ (φ.toLp 2 volume))
    (h₂ : ∀ φ : 𝓢(Euclid3, ℂ), T₂ (φ.toLp p volume) =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ m₂ (φ.toLp 2 volume))
    (φ : 𝓢(Euclid3, ℂ)) :
    (T₁ + T₂) (φ.toLp p volume) =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ (m₁ + m₂) (φ.toLp 2 volume) := by
  rw [add_apply, Lp.fourierMultiplierCLM_add, add_apply]
  filter_upwards [Lp.coeFn_add (T₁ (φ.toLp p volume)) (T₂ (φ.toLp p volume)),
    h₁ φ, h₂ φ, Lp.coeFn_add (Lp.fourierMultiplierCLM ℂ m₁ (φ.toLp 2 volume))
      (Lp.fourierMultiplierCLM ℂ m₂ (φ.toLp 2 volume))] with _ a b c d
  rw [a, Pi.add_apply, b, c, d, Pi.add_apply]

private lemma schwartz_smul_mult {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (c : ℂ) {m : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure Euclid3)}
    {T : Lp ℂ p (volume : Measure Euclid3) →L[ℂ] Lp ℂ p (volume : Measure Euclid3)}
    (hT : ∀ φ : 𝓢(Euclid3, ℂ), T (φ.toLp p volume) =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ m (φ.toLp 2 volume))
    (φ : 𝓢(Euclid3, ℂ)) :
    (c • T) (φ.toLp p volume) =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ (c • m) (φ.toLp 2 volume) := by
  rw [smul_apply, Lp.fourierMultiplierCLM_smul, smul_apply]
  filter_upwards [Lp.coeFn_smul c (T (φ.toLp p volume)), hT φ,
    Lp.coeFn_smul c (Lp.fourierMultiplierCLM ℂ m (φ.toLp 2 volume))] with _ a b d
  rw [a, Pi.smul_apply, b, d, Pi.smul_apply]

/-- Operator PDE identity $\lambda R_{\mathbb{R}^3}(\lambda) - \sum_k \partial_{kk}
R_{\mathbb{R}^3}(\lambda) = \mathrm{id}$. -/
theorem wholeSpaceRes_pde_op {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {lam : ℂ} (hlam : 0 < lam.re) :
    lam • wholeSpaceResBase hp hp_top hlam -
      ∑ k : Fin 3, wholeSpaceResHess hp hp_top hlam k k =
      ContinuousLinearMap.id ℂ (Lp ℂ p (volume : Measure Euclid3)) := by
  set m0 := (memLp_top_resBaseSym hlam).toLp (resBaseSym lam)
  set mH0 := (memLp_top_resHessSym hlam 0 0).toLp (resHessSym lam 0 0)
  set mH1 := (memLp_top_resHessSym hlam 1 1).toLp (resHessSym lam 1 1)
  set mH2 := (memLp_top_resHessSym hlam 2 2).toLp (resHessSym lam 2 2)
  set mH := mH0 + mH1 + mH2
  set mSum := lam • m0 + (-1 : ℂ) • mH
  have hmSum : mSum =ᵐ[volume] fun _ : Euclid3 ↦ (1 : ℂ) := by
    filter_upwards [Lp.coeFn_add (lam • m0) ((-1 : ℂ) • mH),
      Lp.coeFn_smul lam m0, Lp.coeFn_smul (-1 : ℂ) mH,
      Lp.coeFn_add (mH0 + mH1) mH2, Lp.coeFn_add mH0 mH1,
      (memLp_top_resBaseSym hlam).coeFn_toLp,
      (memLp_top_resHessSym hlam 0 0).coeFn_toLp,
      (memLp_top_resHessSym hlam 1 1).coeFn_toLp,
      (memLp_top_resHessSym hlam 2 2).coeFn_toLp]
      with ξ hadd hsm1 hsm2 ha1 ha0 hb hh0 hh1 hh2
    rw [hadd, Pi.add_apply, hsm1, Pi.smul_apply, smul_eq_mul, hsm2, Pi.smul_apply, smul_eq_mul,
      ha1, Pi.add_apply, ha0, Pi.add_apply, hb, hh0, hh1, hh2]
    simp only [resBaseSym, resHessSym]
    have hden := lam_add_four_pi_sq_ne_zero hlam ξ
    have hnorm : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
    field_simp [hden]
    rw [hnorm]; push_cast; ring
  have hS : ∀ φ : 𝓢(Euclid3, ℂ),
      (lam • wholeSpaceResBase hp hp_top hlam +
        (-1 : ℂ) • (wholeSpaceResHess hp hp_top hlam 0 0 +
          wholeSpaceResHess hp hp_top hlam 1 1 +
          wholeSpaceResHess hp hp_top hlam 2 2)) (φ.toLp p volume) =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ mSum (φ.toLp 2 volume) :=
    schwartz_add_mult (schwartz_smul_mult lam (wholeSpaceResBase_schwartz hp hp_top hlam))
      (schwartz_smul_mult (-1 : ℂ) (schwartz_add_mult
        (schwartz_add_mult (wholeSpaceResHess_schwartz hp hp_top hlam 0 0)
          (wholeSpaceResHess_schwartz hp hp_top hlam 1 1))
        (wholeSpaceResHess_schwartz hp hp_top hlam 2 2)))
  have h1 := lpMultiplierCLM_const_eq hp_top 1 mSum hmSum hS
  rw [Fin.sum_univ_three, sub_eq_add_neg, ← neg_one_smul ℂ]
  simpa using h1

end RescaledSymbols

/-! ### Section 2: Weak Derivatives, Distributional Uniqueness, and Harmonic Liouville -/

section WeakDerivAndUniqueness

lemma holderConjugate_of_one_lt {q : ℝ} (hq : 1 < q) :
    q.HolderConjugate (q / (q - 1)) ∧
    (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal (q / (q - 1))) ∧
    1 < q / (q - 1) := by
  have hq0 : q ≠ 0 := by linarith
  have hqm : 0 < q - 1 := by linarith
  have hrc : q.HolderConjugate (q / (q - 1)) := by
    rw [Real.holderConjugate_iff]
    exact ⟨hq, by field_simp [hq0, hqm.ne']; ring⟩
  have hec : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal (q / (q - 1))) := by
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos (by linarith),
      ← ENNReal.ofReal_inv_of_pos (by positivity), inv_div,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hsum : q⁻¹ + (q - 1) / q = 1 := by field_simp [hq0]; ring
    rw [hsum, ENNReal.ofReal_one]
  exact ⟨hrc, hec, (one_lt_div hqm).mpr (by linarith)⟩

/-- Hölder pairing bound on $\mathbb{R}^3$: `f ∈ L^q`, `g ∈ L^{q'}` implies `f * g ∈ L^1` and
`‖∫ f * g‖ ≤ ‖f‖_q ‖g‖_{q'}`. -/
theorem norm_integral_mul_le_lpNorm_mul {q : ℝ} (hq : 1 < q) {f g : Euclid3 → ℂ}
    (hf : MemLp f (ENNReal.ofReal q) (volume : Measure Euclid3))
    (hg : MemLp g (ENNReal.ofReal (q / (q - 1))) (volume : Measure Euclid3)) :
    Integrable (fun x ↦ f x * g x) (volume : Measure Euclid3) ∧
      ‖∫ x : Euclid3, f x * g x‖ ≤
        lpNorm f (ENNReal.ofReal q) (volume : Measure Euclid3) *
          lpNorm g (ENNReal.ofReal (q / (q - 1))) (volume : Measure Euclid3) := by
  obtain ⟨hrc, hec, _⟩ := holderConjugate_of_one_lt hq
  have : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal (q / (q - 1))) := hec
  have hint : Integrable (fun x ↦ f x * g x) (volume : Measure Euclid3) := hf.integrable_mul hg
  refine ⟨hint, (norm_integral_le_integral_norm _).trans ?_⟩
  have hlint : ∫⁻ x : Euclid3, ‖f x * g x‖ₑ ≤
      eLpNorm f (ENNReal.ofReal q) volume * eLpNorm g (ENNReal.ofReal (q / (q - 1))) volume := by
    rw [show (fun x : Euclid3 ↦ ‖f x * g x‖ₑ) = fun x ↦ ‖f x‖ₑ * ‖g x‖ₑ by
      ext x; simp [eNorm_mul]]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hrc
      hf.aestronglyMeasurable.eNorm hg.aestronglyMeasurable.eNorm).trans_eq ?_
    have hq0 : ENNReal.ofReal q ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
    have hq'0 : ENNReal.ofReal (q / (q - 1)) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith [(holderConjugate_of_one_lt hq).2.2]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq'0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
      ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by linarith [(holderConjugate_of_one_lt hq).2.2])]
  have hnorm_eq :
      ∫ x : Euclid3, ‖f x * g x‖ = (∫⁻ x : Euclid3, ‖f x * g x‖ₑ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
      hint.norm.aestronglyMeasurable]
    congr 1; exact lintegral_congr fun x ↦ ofReal_norm _
  rw [hnorm_eq, ← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hlint

/-- Continuity of `f ↦ ∫ f * g` on $L^q(\mathbb{R}^3; \mathbb{C})$ for $g \in L^{q'}$. -/
theorem continuous_integral_mul_lp {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {g : Euclid3 → ℂ} (hg : MemLp g (ENNReal.ofReal (q / (q - 1))) (volume : Measure Euclid3)) :
    Continuous (fun f : Lp ℂ (ENNReal.ofReal q) (volume : Measure Euclid3) ↦
      ∫ x : Euclid3, f x * g x) := by
  let Λ : Lp ℂ (ENNReal.ofReal q) (volume : Measure Euclid3) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ∫ x : Euclid3, f x * g x
        map_add' := fun f₁ f₂ ↦ by
          have hae : (fun x ↦ (f₁ + f₂) x * g x) =ᵐ[volume]
              fun x ↦ f₁ x * g x + f₂ x * g x :=
            (Lp.coeFn_add f₁ f₂).mono fun _ hx ↦ by simp only [hx, Pi.add_apply, add_mul]
          rw [integral_congr_ae hae, integral_add
            (norm_integral_mul_le_lpNorm_mul hq (Lp.memLp f₁) hg).1
            (norm_integral_mul_le_lpNorm_mul hq (Lp.memLp f₂) hg).1]
        map_smul' := fun c f ↦ by
          have hae : (fun x ↦ (c • f) x * g x) =ᵐ[volume] fun x ↦ c * (f x * g x) :=
            (Lp.coeFn_smul c f).mono fun _ hx ↦ by
              simp only [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
          rw [integral_congr_ae hae, integral_const_mul]; rfl }
      (lpNorm g (ENNReal.ofReal (q / (q - 1))) volume) fun f ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hbd := (norm_integral_mul_le_lpNorm_mul hq (Lp.memLp f) hg).2
        rw [Lp.norm_def, ← toReal_eLpNorm, mul_comm]
        exact hbd
  exact Λ.continuous

/-- Continuity of `φ ↦ ∫ u * φ` on Schwartz space $\mathcal{S}(\mathbb{R}^3; \mathbb{C})$ for
$u \in L^q(\mathbb{R}^3; \mathbb{C})$. -/
theorem continuous_integral_mul_schwartz {q : ℝ} (hq : 1 < q) {u : Euclid3 → ℂ}
    (hu : MemLp u (ENNReal.ofReal q) (volume : Measure Euclid3)) :
    Continuous (fun φ : 𝓢(Euclid3, ℂ) ↦ ∫ x : Euclid3, u x * φ x) := by
  obtain ⟨_, _, hq'⟩ := holderConjugate_of_one_lt hq
  have : Fact (1 ≤ ENNReal.ofReal (q / (q - 1))) := ⟨(ofReal_q_gt_one hq').le⟩
  have hqq : (q / (q - 1)) / (q / (q - 1) - 1) = q := by
    have hqm : q - 1 ≠ 0 := by linarith
    field_simp [hqm]; ring
  have hcont_lp := continuous_integral_mul_lp hq' (g := u) (by rwa [hqq])
  have hcomp : Continuous (fun φ : 𝓢(Euclid3, ℂ) ↦
      ∫ x : Euclid3, (φ.toLp (ENNReal.ofReal (q / (q - 1))) volume) x * u x) :=
    hcont_lp.comp (SchwartzMap.toLpCLM ℝ ℂ (ENNReal.ofReal (q / (q - 1))) volume).continuous
  refine hcomp.congr fun φ ↦ integral_congr_ae ?_
  filter_upwards [φ.coeFn_toLp (ENNReal.ofReal (q / (q - 1))) volume] with x hx
  rw [hx, mul_comm]

/-- Complex weak derivative on $\mathbb{R}^3$ from complex-valued distributional pairing against
real smooth compactly supported test functions. -/
theorem hasComplexMultiIndexWeakDeriv_univ_of_integral_eq {α : Fin 3 → ℕ}
    {u w : Euclid3 → ℂ}
    (hu : LocallyIntegrable u (volume : Measure Euclid3))
    (hw : LocallyIntegrable w (volume : Measure Euclid3))
    (hpair : ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Set.univ φ →
      ∫ x : Euclid3, u x * (multiIndexPartialDeriv α φ x : ℂ) =
        (-1 : ℂ) ^ multiIndexAbs α * ∫ x : Euclid3, w x * (φ x : ℂ)) :
    HasComplexMultiIndexWeakDeriv Set.univ α u w := by
  have hint {f : Euclid3 → ℂ} (hf : LocallyIntegrable f (volume : Measure Euclid3))
      {ψ : Euclid3 → ℝ} (hψ : IsSmoothCompactSupportedOn Set.univ ψ) :
      Integrable (fun x : Euclid3 ↦ f x * (ψ x : ℂ)) (volume : Measure Euclid3) := by
    have hsm := hf.integrable_smul_left_of_hasCompactSupport
      (Complex.ofRealCLM.contDiff.comp hψ.2.1).continuous
      (hψ.1.comp_left Complex.ofReal_zero)
    exact hsm.congr (Eventually.of_forall fun x ↦ by simp [mul_comm])
  have hpow : (-1 : ℂ) ^ multiIndexAbs α = (((-1 : ℝ) ^ multiIndexAbs α : ℝ) : ℂ) := by
    push_cast; rfl
  have hre_pow : ((-1 : ℂ) ^ multiIndexAbs α).re = (-1 : ℝ) ^ multiIndexAbs α := by
    rw [hpow, Complex.ofReal_re]
  have him_pow : ((-1 : ℂ) ^ multiIndexAbs α).im = 0 := by
    rw [hpow, Complex.ofReal_im]
  refine ⟨⟨Complex.reCLM.locallyIntegrableOn_comp (hu.locallyIntegrableOn Set.univ),
      Complex.reCLM.locallyIntegrableOn_comp (hw.locallyIntegrableOn Set.univ),
      fun φ hφ ↦ ?_⟩,
    ⟨Complex.imCLM.locallyIntegrableOn_comp (hu.locallyIntegrableOn Set.univ),
      Complex.imCLM.locallyIntegrableOn_comp (hw.locallyIntegrableOn Set.univ),
      fun φ hφ ↦ ?_⟩⟩
  · have heq := congrArg Complex.re (hpair φ hφ)
    have hL := Complex.reCLM.integral_comp_comm (hint hu (hφ.multiIndexPartialDeriv α))
    have hR := Complex.reCLM.integral_comp_comm (hint hw hφ)
    change (∫ x : Euclid3, (u x * (multiIndexPartialDeriv α φ x : ℂ)).re) =
      (∫ x : Euclid3, u x * (multiIndexPartialDeriv α φ x : ℂ)).re at hL
    change (∫ x : Euclid3, (w x * (φ x : ℂ)).re) =
      (∫ x : Euclid3, w x * (φ x : ℂ)).re at hR
    rw [← hL, Complex.mul_re, ← hR, hre_pow, him_pow, zero_mul, sub_zero] at heq
    simpa [Measure.restrict_univ] using heq
  · have heq := congrArg Complex.im (hpair φ hφ)
    have hL := Complex.imCLM.integral_comp_comm (hint hu (hφ.multiIndexPartialDeriv α))
    have hR := Complex.imCLM.integral_comp_comm (hint hw hφ)
    change (∫ x : Euclid3, (u x * (multiIndexPartialDeriv α φ x : ℂ)).im) =
      (∫ x : Euclid3, u x * (multiIndexPartialDeriv α φ x : ℂ)).im at hL
    change (∫ x : Euclid3, (w x * (φ x : ℂ)).im) =
      (∫ x : Euclid3, w x * (φ x : ℂ)).im at hR
    rw [← hL, Complex.mul_im, ← hR, hre_pow, him_pow, zero_mul, add_zero] at heq
    simpa [Measure.restrict_univ] using heq

/-- View a real smooth compactly supported test function as a complex Schwartz function. -/
private def realTestToSchwartz {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Set.univ φ) : 𝓢(Euclid3, ℂ) :=
  (hφ.1.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ.2.1)

private lemma realTestToSchwartz_apply {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Set.univ φ) (x : Euclid3) :
    realTestToSchwartz hφ x = (φ x : ℂ) := rfl

private lemma lineDeriv_realTestToSchwartz {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Set.univ φ) (k : Fin 3) (x : Euclid3) :
    (∂_{EuclideanSpace.single k (1 : ℝ)} (realTestToSchwartz hφ)) x =
      (partialDerivReal k φ x : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change fderiv ℝ (Complex.ofRealCLM ∘ φ) x (EuclideanSpace.single k (1 : ℝ)) = _
  rw [(Complex.ofRealCLM.hasFDerivAt.comp x
    ((hφ.2.1.differentiable (by simp) x).hasFDerivAt)).fderiv]
  simp [partialDerivReal_apply]

private lemma lineDeriv2_realTestToSchwartz {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Set.univ φ) (k l : Fin 3) (x : Euclid3) :
    (∂_{EuclideanSpace.single l (1 : ℝ)}
        (∂_{EuclideanSpace.single k (1 : ℝ)} (realTestToSchwartz hφ))) x =
      (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex l) φ x : ℂ) := by
  have h1 : ∂_{EuclideanSpace.single k (1 : ℝ)} (realTestToSchwartz hφ) =
      realTestToSchwartz (hφ.partialDerivReal k) := by
    ext y; exact lineDeriv_realTestToSchwartz hφ k y
  rw [h1, lineDeriv_realTestToSchwartz (hφ.partialDerivReal k) l x]
  have hadd := multiIndexPartialDeriv_add (unitMultiIndex l) (unitMultiIndex k) hφ.2.1
  rw [add_comm] at hadd
  rw [hadd, multiIndexPartialDeriv_unitMultiIndex, multiIndexPartialDeriv_unitMultiIndex]

private lemma laplacian_realTestToSchwartz {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Set.univ φ) (x : Euclid3) :
    (Δ (realTestToSchwartz hφ)) x =
      ∑ k : Fin 3, (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ) := by
  rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ), sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply]
  exact lineDeriv2_realTestToSchwartz hφ k k x

/-- First-order weak derivative on $\mathbb{R}^3$ for two $L^q$ Fourier multipliers whose symbols
satisfy $m_2(\xi) = (2\pi i \xi_k) m_1(\xi)$ a.e. -/
theorem hasWeakDeriv_unit_of_multiplier {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {m₁ m₂ : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure Euclid3)}
    {T₁ T₂ : Lp ℂ (ENNReal.ofReal q) (volume : Measure Euclid3) →L[ℂ]
      Lp ℂ (ENNReal.ofReal q) (volume : Measure Euclid3)}
    (h₁ : ∀ ψ : 𝓢(Euclid3, ℂ), T₁ (ψ.toLp (ENNReal.ofReal q) volume) =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ m₁ (ψ.toLp 2 volume))
    (h₂ : ∀ ψ : 𝓢(Euclid3, ℂ), T₂ (ψ.toLp (ENNReal.ofReal q) volume) =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ m₂ (ψ.toLp 2 volume))
    (k : Fin 3)
    (hsym : ∀ᵐ ξ ∂(volume : Measure Euclid3),
      m₂ ξ = (2 * Real.pi * Complex.I * (ξ k : ℂ)) * m₁ ξ)
    (f : Lp ℂ (ENNReal.ofReal q) (volume : Measure Euclid3)) :
    HasComplexMultiIndexWeakDeriv Set.univ (unitMultiIndex k) (T₁ f) (T₂ f) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := (ofReal_q_gt_one hq).le
  refine hasComplexMultiIndexWeakDeriv_univ_of_integral_eq
    ((Lp.memLp (T₁ f)).locallyIntegrable hp1) ((Lp.memLp (T₂ f)).locallyIntegrable hp1)
    fun φ hφ ↦ ?_
  rw [multiIndexAbs_unitMultiIndex, pow_one, multiIndexPartialDeriv_unitMultiIndex]
  have hd : DenseRange
      (SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal q) (volume : Measure Euclid3)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofReal_ne_top
  have hcontL : Continuous (fun g : Lp ℂ (ENNReal.ofReal q) (volume : Measure Euclid3) ↦
      ∫ x : Euclid3, (T₁ g) x * (partialDerivReal k φ x : ℂ)) :=
    (continuous_integral_mul_lp hq
      ((realTestToSchwartz (hφ.partialDerivReal k)).memLp _ volume)).comp T₁.continuous
  have hcontR : Continuous (fun g : Lp ℂ (ENNReal.ofReal q) (volume : Measure Euclid3) ↦
      (-1 : ℂ) * ∫ x : Euclid3, (T₂ g) x * (φ x : ℂ)) :=
    continuous_const.mul ((continuous_integral_mul_lp hq
      ((realTestToSchwartz hφ).memLp _ volume)).comp T₂.continuous)
  refine congrFun (hd.equalizer hcontL hcontR (funext fun ψ ↦ ?_)) f
  dsimp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
  let Φ : 𝓢(Euclid3, ℂ) := realTestToSchwartz hφ
  let dΦ : 𝓢(Euclid3, ℂ) := ∂_{EuclideanSpace.single k (1 : ℝ)} Φ
  have hL : ∫ x : Euclid3, (T₁ (ψ.toLp (ENNReal.ofReal q) volume)) x *
        (partialDerivReal k φ x : ℂ) =
      inner ℂ (dΦ.toLp 2 volume) (Lp.fourierMultiplierCLM ℂ m₁ (ψ.toLp 2 volume)) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h₁ ψ, dΦ.coeFn_toLp 2 volume] with x hx1 hx2
    rw [hx1, hx2, lineDeriv_realTestToSchwartz hφ k x]
    simp only [RCLike.inner_apply, Complex.conj_ofReal]
  have hR : ∫ x : Euclid3, (T₂ (ψ.toLp (ENNReal.ofReal q) volume)) x * (φ x : ℂ) =
      inner ℂ (Φ.toLp 2 volume) (Lp.fourierMultiplierCLM ℂ m₂ (ψ.toLp 2 volume)) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h₂ ψ, Φ.coeFn_toLp 2 volume] with x hx1 hx2
    rw [hx1, hx2, realTestToSchwartz_apply hφ x]
    simp only [RCLike.inner_apply, Complex.conj_ofReal]
  rw [hL, hR, Lp.inner_fourierMultiplierCLM_apply, Lp.inner_fourierMultiplierCLM_apply,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hsym,
    (SchwartzMap.toLp_fourier_eq (f := dΦ) ▸ (𝓕 dΦ).coeFn_toLp 2 volume),
    (SchwartzMap.toLp_fourier_eq (f := Φ) ▸ (𝓕 Φ).coeFn_toLp 2 volume)] with
      ξ hsym_ξ hfd hf
  rw [hfd, hf]
  dsimp only [dΦ]
  rw [SchwartzMap.fourier_lineDerivOp_apply, EuclideanSpace.inner_single_right,
    one_mul, inner_smul_left, hsym_ξ]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, conj_trivial]
  ring

/-- Second-order weak derivative on $\mathbb{R}^3$ for two $L^q$ Fourier multipliers whose symbols
satisfy $m_2(\xi) = -4\pi^2 \xi_k \xi_l m_1(\xi)$ a.e. -/
theorem hasWeakDeriv_hess_of_multiplier {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {m₁ m₂ : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure Euclid3)}
    {T₁ T₂ : Lp ℂ (ENNReal.ofReal q) (volume : Measure Euclid3) →L[ℂ]
      Lp ℂ (ENNReal.ofReal q) (volume : Measure Euclid3)}
    (h₁ : ∀ ψ : 𝓢(Euclid3, ℂ), T₁ (ψ.toLp (ENNReal.ofReal q) volume) =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ m₁ (ψ.toLp 2 volume))
    (h₂ : ∀ ψ : 𝓢(Euclid3, ℂ), T₂ (ψ.toLp (ENNReal.ofReal q) volume) =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ m₂ (ψ.toLp 2 volume))
    (k l : Fin 3)
    (hsym : ∀ᵐ ξ ∂(volume : Measure Euclid3),
      m₂ ξ = (-((4 * Real.pi ^ 2 : ℝ) : ℂ) * (ξ k : ℂ) * (ξ l : ℂ)) * m₁ ξ)
    (f : Lp ℂ (ENNReal.ofReal q) (volume : Measure Euclid3)) :
    HasComplexMultiIndexWeakDeriv Set.univ
      (unitMultiIndex k + unitMultiIndex l) (T₁ f) (T₂ f) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := (ofReal_q_gt_one hq).le
  refine hasComplexMultiIndexWeakDeriv_univ_of_integral_eq
    ((Lp.memLp (T₁ f)).locallyIntegrable hp1) ((Lp.memLp (T₂ f)).locallyIntegrable hp1)
    fun φ hφ ↦ ?_
  have habs : multiIndexAbs (unitMultiIndex k + unitMultiIndex l) = 2 := by
    simp [multiIndexAbs, Finset.sum_add_distrib, unitMultiIndex]
  rw [habs, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_mul]
  have hd : DenseRange
      (SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal q) (volume : Measure Euclid3)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofReal_ne_top
  have hcontL : Continuous (fun g : Lp ℂ (ENNReal.ofReal q) (volume : Measure Euclid3) ↦
      ∫ x : Euclid3, (T₁ g) x *
        (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex l) φ x : ℂ)) :=
    (continuous_integral_mul_lp hq
      ((realTestToSchwartz (hφ.multiIndexPartialDeriv _)).memLp _ volume)).comp T₁.continuous
  have hcontR : Continuous (fun g : Lp ℂ (ENNReal.ofReal q) (volume : Measure Euclid3) ↦
      ∫ x : Euclid3, (T₂ g) x * (φ x : ℂ)) :=
    (continuous_integral_mul_lp hq ((realTestToSchwartz hφ).memLp _ volume)).comp T₂.continuous
  refine congrFun (hd.equalizer hcontL hcontR (funext fun ψ ↦ ?_)) f
  dsimp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
  let Φ : 𝓢(Euclid3, ℂ) := realTestToSchwartz hφ
  let d2Φ : 𝓢(Euclid3, ℂ) :=
    ∂_{EuclideanSpace.single l (1 : ℝ)} (∂_{EuclideanSpace.single k (1 : ℝ)} Φ)
  have hL : ∫ x : Euclid3, (T₁ (ψ.toLp (ENNReal.ofReal q) volume)) x *
        (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex l) φ x : ℂ) =
      inner ℂ (d2Φ.toLp 2 volume) (Lp.fourierMultiplierCLM ℂ m₁ (ψ.toLp 2 volume)) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h₁ ψ, d2Φ.coeFn_toLp 2 volume] with x hx1 hx2
    rw [hx1, hx2, lineDeriv2_realTestToSchwartz hφ k l x]
    simp only [RCLike.inner_apply, Complex.conj_ofReal]
  have hR : ∫ x : Euclid3, (T₂ (ψ.toLp (ENNReal.ofReal q) volume)) x * (φ x : ℂ) =
      inner ℂ (Φ.toLp 2 volume) (Lp.fourierMultiplierCLM ℂ m₂ (ψ.toLp 2 volume)) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h₂ ψ, Φ.coeFn_toLp 2 volume] with x hx1 hx2
    rw [hx1, hx2, realTestToSchwartz_apply hφ x]
    simp only [RCLike.inner_apply, Complex.conj_ofReal]
  rw [hL, hR, Lp.inner_fourierMultiplierCLM_apply, Lp.inner_fourierMultiplierCLM_apply]
  refine integral_congr_ae ?_
  filter_upwards [hsym,
    (SchwartzMap.toLp_fourier_eq (f := d2Φ) ▸ (𝓕 d2Φ).coeFn_toLp 2 volume),
    (SchwartzMap.toLp_fourier_eq (f := Φ) ▸ (𝓕 Φ).coeFn_toLp 2 volume)] with
      ξ hsym_ξ hfd hf
  rw [hfd, hf]
  dsimp only [d2Φ]
  rw [SchwartzMap.fourier_lineDerivOp_apply, SchwartzMap.fourier_lineDerivOp_apply,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right,
    one_mul, one_mul, smul_smul, inner_smul_left, hsym_ξ]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, conj_trivial]
  push_cast
  linear_combination
    (4 * (Real.pi : ℂ) ^ 2 * (ξ k : ℂ) * (ξ l : ℂ) *
      (m₁ ξ * inner ℂ (𝓕 Φ ξ) (𝓕 (ψ.toLp 2 volume) ξ))) * Complex.I_sq

/-- Weak gradient, weak Hessian, and weak derivative of gradient for `wholeSpaceResBase`. -/
theorem wholeSpaceRes_weak_derivs {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {lam : ℂ} (hlam : 0 < lam.re) (f : Lp ℂ (ENNReal.ofReal q) (volume : Measure Euclid3)) :
    let hp : (1 : ℝ≥0∞) < ENNReal.ofReal q :=
      ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hq)).mpr hq
    (∀ k : Fin 3, HasComplexMultiIndexWeakDeriv Set.univ (unitMultiIndex k)
      (wholeSpaceResBase hp ENNReal.ofReal_ne_top hlam f)
      (wholeSpaceResGrad hp ENNReal.ofReal_ne_top hlam k f)) ∧
    (∀ k l : Fin 3, HasComplexMultiIndexWeakDeriv Set.univ (unitMultiIndex k + unitMultiIndex l)
      (wholeSpaceResBase hp ENNReal.ofReal_ne_top hlam f)
      (wholeSpaceResHess hp ENNReal.ofReal_ne_top hlam k l f)) ∧
    (∀ k l : Fin 3, HasComplexMultiIndexWeakDeriv Set.univ (unitMultiIndex l)
      (wholeSpaceResGrad hp ENNReal.ofReal_ne_top hlam k f)
      (wholeSpaceResHess hp ENNReal.ofReal_ne_top hlam k l f)) := by
  intro hp
  refine ⟨fun k ↦ hasWeakDeriv_unit_of_multiplier hq
      (wholeSpaceResBase_schwartz hp ENNReal.ofReal_ne_top hlam)
      (wholeSpaceResGrad_schwartz hp ENNReal.ofReal_ne_top hlam k) k ?_ f,
    fun k l ↦ hasWeakDeriv_hess_of_multiplier hq
      (wholeSpaceResBase_schwartz hp ENNReal.ofReal_ne_top hlam)
      (wholeSpaceResHess_schwartz hp ENNReal.ofReal_ne_top hlam k l) k l ?_ f,
    fun k l ↦ hasWeakDeriv_unit_of_multiplier hq
      (wholeSpaceResGrad_schwartz hp ENNReal.ofReal_ne_top hlam k)
      (wholeSpaceResHess_schwartz hp ENNReal.ofReal_ne_top hlam k l) l ?_ f⟩
  · filter_upwards [(memLp_top_resGradSym hlam k).coeFn_toLp,
      (memLp_top_resBaseSym hlam).coeFn_toLp] with ξ h1 h2
    rw [h1, h2]; simp only [resGradSym, resBaseSym]; ring
  · filter_upwards [(memLp_top_resHessSym hlam k l).coeFn_toLp,
      (memLp_top_resBaseSym hlam).coeFn_toLp] with ξ h1 h2
    rw [h1, h2]; simp only [resHessSym, resBaseSym]; ring
  · filter_upwards [(memLp_top_resHessSym hlam k l).coeFn_toLp,
      (memLp_top_resGradSym hlam k).coeFn_toLp] with ξ h1 h2
    rw [h1, h2]; simp only [resHessSym, resGradSym]
    rw [mul_div_assoc']; congr 1
    push_cast
    linear_combination -(4 * (Real.pi : ℂ) ^ 2 * (ξ k : ℂ) * (ξ l : ℂ)) * Complex.I_sq

/-- Distributional PDE for `wholeSpaceResBase`:
$\int R_\lambda f \cdot (\lambda \varphi - \Delta \varphi) = \int f \cdot \varphi$. -/
theorem wholeSpaceResBase_distributional_pde {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {lam : ℂ} (hlam : 0 < lam.re) (f : Lp ℂ (ENNReal.ofReal q) (volume : Measure Euclid3))
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    let hp : (1 : ℝ≥0∞) < ENNReal.ofReal q :=
      ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hq)).mpr hq
    ∫ x : Euclid3, wholeSpaceResBase hp ENNReal.ofReal_ne_top hlam f x *
      (lam * (φ x : ℂ) -
        ∑ k : Fin 3, (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ)) =
      ∫ x : Euclid3, f x * (φ x : ℂ) := by
  intro hp
  have hwd := (wholeSpaceRes_weak_derivs hq hlam f).2.1
  set v := wholeSpaceResBase hp ENNReal.ofReal_ne_top hlam f
  let h (k : Fin 3) := wholeSpaceResHess hp ENNReal.ofReal_ne_top hlam k k f
  have hpair (k : Fin 3) :
      ∫ x : Euclid3, v x *
        (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ) =
        ∫ x : Euclid3, h k x * (φ x : ℂ) := by
    have hp' := (hwd k k).setIntegral_mul_eq hφ
    have habs : multiIndexAbs (unitMultiIndex k + unitMultiIndex k) = 2 := by
      simp [multiIndexAbs, Finset.sum_add_distrib, unitMultiIndex]
    simpa [Measure.restrict_univ, habs] using hp'
  have hint_v (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn Set.univ ψ) :
      Integrable (fun x : Euclid3 ↦ v x * (ψ x : ℂ)) volume :=
    (norm_integral_mul_le_lpNorm_mul hq (Lp.memLp v)
      ((realTestToSchwartz hψ).memLp _ volume)).1
  have hint_h (k : Fin 3) : Integrable (fun x : Euclid3 ↦ h k x * (φ x : ℂ)) volume :=
    (norm_integral_mul_le_lpNorm_mul hq (Lp.memLp (h k))
      ((realTestToSchwartz hφ).memLp _ volume)).1
  have hmul : (fun x : Euclid3 ↦ v x * (lam * (φ x : ℂ) -
        ∑ k : Fin 3, (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ))) =
      fun x ↦ lam * (v x * (φ x : ℂ)) -
        ∑ k : Fin 3,
          v x * (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ) := by
    ext x; simp only [mul_sub, Finset.mul_sum]; ring
  rw [hmul, integral_sub ((hint_v φ hφ).const_mul lam)
      (integrable_finsetSum _ fun k _ ↦ hint_v _ (hφ.multiIndexPartialDeriv _)),
    integral_const_mul, integral_finsetSum _ fun k _ ↦ hint_v _ (hφ.multiIndexPartialDeriv _)]
  simp_rw [hpair]
  rw [← integral_const_mul, ← integral_finsetSum _ fun k _ ↦ hint_h k,
    ← integral_sub ((hint_v φ hφ).const_mul lam) (integrable_finsetSum _ fun k _ ↦ hint_h k)]
  have hop := congrArg (fun T ↦ T f) (wholeSpaceRes_pde_op hp ENNReal.ofReal_ne_top hlam)
  simp only [sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.id_apply] at hop
  refine integral_congr_ae ?_
  have hsum : (h 0 + h 1 + h 2 : Lp ℂ (ENNReal.ofReal q) volume) = ∑ k : Fin 3, h k := by
    rw [Fin.sum_univ_three]
  filter_upwards [Lp.coeFn_sub (lam • v) (∑ k : Fin 3, h k), Lp.coeFn_smul lam v,
    Lp.coeFn_add (h 0 + h 1) (h 2), Lp.coeFn_add (h 0) (h 1)] with x hsub hsm ha1 ha0
  have hfx : f x = (lam • v - ∑ k : Fin 3, h k) x :=
    congrArg (fun g : Lp ℂ _ volume ↦ g x) hop.symm
  rw [hfx, hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, ← hsum, ha1, Pi.add_apply, ha0,
    Pi.add_apply, Fin.sum_univ_three]
  ring

/-- Lifting a real $C_c^\infty(\mathbb{R}^3; \mathbb{R})$ distributional identity to all complex
Schwartz test functions $\varphi \in \mathcal{S}(\mathbb{R}^3; \mathbb{C})$ via density of
compactly supported Schwartz functions. -/
private lemma integral_mul_schwartz_eq_zero_of_real_cc {u : Euclid3 → ℂ}
    {L : 𝓢(Euclid3, ℂ) →L[ℂ] 𝓢(Euclid3, ℂ)}
    (hcont : Continuous (fun η : 𝓢(Euclid3, ℂ) ↦ ∫ x : Euclid3, u x * η x))
    (hint : ∀ η : 𝓢(Euclid3, ℂ), Integrable (fun x : Euclid3 ↦ u x * η x) volume)
    (hreal : ∀ φ : Euclid3 → ℝ, ∀ hφ : IsSmoothCompactSupportedOn Set.univ φ,
      ∫ x : Euclid3, u x * L (realTestToSchwartz hφ) x = 0)
    (φ : 𝓢(Euclid3, ℂ)) :
    ∫ x : Euclid3, u x * L φ x = 0 := by
  exact (SchwartzMap.dense_hasCompactSupport (E := Euclid3) (F := ℂ)).induction
    (fun ψ hψ ↦ by
      have hre : IsSmoothCompactSupportedOn Set.univ (fun x ↦ (ψ x).re) :=
        ⟨hψ.comp_left Complex.zero_re,
          Complex.reCLM.contDiff.comp (ψ.smooth ⊤), subset_univ _⟩
      have him : IsSmoothCompactSupportedOn Set.univ (fun x ↦ (ψ x).im) :=
        ⟨hψ.comp_left Complex.zero_im,
          Complex.imCLM.contDiff.comp (ψ.smooth ⊤), subset_univ _⟩
      have hdecomp : ψ = realTestToSchwartz hre + Complex.I • realTestToSchwartz him := by
        ext x; apply Complex.ext <;> simp [realTestToSchwartz_apply]
      change ∫ x : Euclid3, u x * L ψ x = 0
      rw [hdecomp, map_add, map_smul]
      have hsplit : (fun x : Euclid3 ↦ u x * (L (realTestToSchwartz hre) x +
            Complex.I * L (realTestToSchwartz him) x)) =
          fun x ↦ u x * L (realTestToSchwartz hre) x +
            Complex.I * (u x * L (realTestToSchwartz him) x) := by ext x; ring
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [hsplit, integral_add (hint _) ((hint _).const_mul Complex.I), integral_const_mul,
        hreal _ hre, hreal _ him, mul_zero, add_zero])
    (isClosed_eq (hcont.comp L.continuous) continuous_const) φ

/-- Shared Schwartz-duality core for whole-space resolvent uniqueness and $L^q$–$L^r$
compatibility. -/
private lemma ae_eq_zero_of_distributional_resolvent_schwartz {lam : ℂ} (hlam : 0 < lam.re)
    {u : Euclid3 → ℂ} (hloc : LocallyIntegrable u (volume : Measure Euclid3))
    (hcont : Continuous (fun η : 𝓢(Euclid3, ℂ) ↦ ∫ x : Euclid3, u x * η x))
    (hint : ∀ η : 𝓢(Euclid3, ℂ), Integrable (fun x : Euclid3 ↦ u x * η x) volume)
    (hpde : ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Set.univ φ →
      ∫ x : Euclid3, u x * (lam * (φ x : ℂ) -
        ∑ k : Fin 3,
          (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ)) = 0) :
    u =ᵐ[volume] 0 := by
  let L : 𝓢(Euclid3, ℂ) →L[ℂ] 𝓢(Euclid3, ℂ) :=
    lam • ContinuousLinearMap.id ℂ 𝓢(Euclid3, ℂ) -
      LineDeriv.laplacianCLM ℂ Euclid3 𝓢(Euclid3, ℂ)
  have hL_def (φ : 𝓢(Euclid3, ℂ)) : L φ = lam • φ - Δ φ := by
    simp [L, SchwartzMap.laplacianCLM_eq]
  have hSch : ∀ φ : 𝓢(Euclid3, ℂ), ∫ x : Euclid3, u x * L φ x = 0 :=
    integral_mul_schwartz_eq_zero_of_real_cc hcont hint fun φ hφ ↦ by
      simpa only [hL_def, sub_apply, smul_apply, smul_eq_mul, realTestToSchwartz_apply,
        laplacian_realTestToSchwartz] using hpde φ hφ
  have hInv_all : ∀ h : 𝓢(Euclid3, ℂ), ∫ x : Euclid3, u x * (𝓕⁻ h) x = 0 :=
    (SchwartzMap.dense_hasCompactSupport (E := Euclid3) (F := ℂ)).induction
      (fun k hk ↦ by
        obtain ⟨A, hA⟩ := mihlin_resBaseSym
        let g : 𝓢(Euclid3, ℂ) := hk.mul_left.toSchwartzMap ((hA lam hlam).1.mul (k.smooth ⊤))
        have hEq : L (𝓕⁻ g) = 𝓕⁻ k := by
          apply (FourierTransform.fourierCLE ℂ 𝓢(Euclid3, ℂ)).injective
          ext ξ
          rw [hL_def, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
          change lam * (𝓕 (𝓕⁻ g)) ξ - (𝓕 (Δ (𝓕⁻ g))) ξ = (𝓕 (𝓕⁻ k)) ξ
          rw [SchwartzMap.fourier_laplacian_apply, FourierTransform.fourier_fourierInv_eq,
            FourierTransform.fourier_fourierInv_eq]
          change lam * (resBaseSym lam ξ * k ξ) -
            (-((2 * Real.pi) ^ 2 : ℝ) * ‖ξ‖ ^ 2) • (resBaseSym lam ξ * k ξ) = k ξ
          rw [Complex.real_smul]
          simp only [resBaseSym]
          have hden := lam_add_four_pi_sq_ne_zero hlam ξ
          push_cast at hden ⊢
          field_simp [hden]; ring
        change ∫ x : Euclid3, u x * (𝓕⁻ k) x = 0
        rw [← hEq]; exact hSch (𝓕⁻ g))
      (isClosed_eq (hcont.comp (FourierTransform.fourierInvCLM ℂ 𝓢(Euclid3, ℂ)).continuous)
        continuous_const)
  have hzero := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hloc.locallyIntegrableOn Set.univ) fun φ hφ_cd hφ_cs _ ↦ by
      have hφ : IsSmoothCompactSupportedOn Set.univ φ := ⟨hφ_cs, hφ_cd, subset_univ _⟩
      have h := hInv_all (𝓕 (realTestToSchwartz hφ))
      rw [FourierTransform.fourierInv_fourier_eq] at h
      simpa only [realTestToSchwartz_apply, Complex.real_smul, mul_comm] using h
  exact hzero.mono fun x hx ↦ hx (mem_univ x)

/-- **Whole-space distributional resolvent uniqueness**: any $u \in L^q(\mathbb{R}^3; \mathbb{C})$
($1 < q < \infty$) solving $(\lambda - \Delta) u = 0$ distributionally ($\mathrm{Re}\,\lambda > 0$)
vanishes almost everywhere. -/
theorem ae_eq_zero_of_distributional_resolvent_univ {q : ℝ} (hq : 1 < q) {lam : ℂ}
    (hlam : 0 < lam.re) {u : Euclid3 → ℂ}
    (hu : MemLp u (ENNReal.ofReal q) (volume : Measure Euclid3))
    (hpde : ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Set.univ φ →
      ∫ x : Euclid3, u x * (lam * (φ x : ℂ) -
        ∑ k : Fin 3,
          (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ)) = 0) :
    u =ᵐ[volume] 0 :=
  ae_eq_zero_of_distributional_resolvent_schwartz hlam
    (hu.locallyIntegrable (ofReal_q_gt_one hq).le)
    (continuous_integral_mul_schwartz hq hu)
    (fun η ↦ (norm_integral_mul_le_lpNorm_mul hq hu (η.memLp _ volume)).1)
    hpde

/-- Unconditional $L^q$–$L^r$ compatibility of `wholeSpaceResBase`, `Grad`, and `Hess`:
for any $1 < q, r < \infty$ and $f \in L^q \cap L^r$, the $L^q$ and $L^r$ resolvents agree a.e. -/
theorem wholeSpaceRes_compat {q r : ℝ} (hq : 1 < q) (hr : 1 < r)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal r)]
    {lam : ℂ} (hlam : 0 < lam.re) {f : Euclid3 → ℂ}
    (hfq : MemLp f (ENNReal.ofReal q) (volume : Measure Euclid3))
    (hfr : MemLp f (ENNReal.ofReal r) (volume : Measure Euclid3)) :
    let hpq : (1 : ℝ≥0∞) < ENNReal.ofReal q :=
      ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hq)).mpr hq
    let hpr : (1 : ℝ≥0∞) < ENNReal.ofReal r :=
      ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hr)).mpr hr
    (wholeSpaceResBase hpq ENNReal.ofReal_ne_top hlam (hfq.toLp f) =ᵐ[volume]
      wholeSpaceResBase hpr ENNReal.ofReal_ne_top hlam (hfr.toLp f)) ∧
    (∀ k : Fin 3,
      wholeSpaceResGrad hpq ENNReal.ofReal_ne_top hlam k (hfq.toLp f) =ᵐ[volume]
      wholeSpaceResGrad hpr ENNReal.ofReal_ne_top hlam k (hfr.toLp f)) ∧
    (∀ k l : Fin 3,
      wholeSpaceResHess hpq ENNReal.ofReal_ne_top hlam k l (hfq.toLp f) =ᵐ[volume]
      wholeSpaceResHess hpr ENNReal.ofReal_ne_top hlam k l (hfr.toLp f)) := by
  intro hpq hpr
  set vq := wholeSpaceResBase hpq ENNReal.ofReal_ne_top hlam (hfq.toLp f)
  set vr := wholeSpaceResBase hpr ENNReal.ofReal_ne_top hlam (hfr.toLp f)
  have hint_diff (η : 𝓢(Euclid3, ℂ)) :
      Integrable (fun x : Euclid3 ↦ (vq x - vr x) * η x) volume :=
    ((norm_integral_mul_le_lpNorm_mul hq (Lp.memLp vq) (η.memLp _ volume)).1.sub
      (norm_integral_mul_le_lpNorm_mul hr (Lp.memLp vr) (η.memLp _ volume)).1).congr
        (Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)
  have hcont_diff :
      Continuous (fun η : 𝓢(Euclid3, ℂ) ↦ ∫ x : Euclid3, (vq x - vr x) * η x) := by
    refine ((continuous_integral_mul_schwartz hq (Lp.memLp vq)).sub
      (continuous_integral_mul_schwartz hr (Lp.memLp vr))).congr fun η ↦ ?_
    have hi1 := (norm_integral_mul_le_lpNorm_mul hq (Lp.memLp vq) (η.memLp _ volume)).1
    have hi2 := (norm_integral_mul_le_lpNorm_mul hr (Lp.memLp vr) (η.memLp _ volume)).1
    dsimp only [Pi.sub_apply]
    rw [← integral_sub hi1 hi2]; congr 1; ext x; ring
  have hbase : vq =ᵐ[volume] vr := by
    have hdiff := ae_eq_zero_of_distributional_resolvent_schwartz (u := fun x ↦ vq x - vr x) hlam
      (((Lp.memLp vq).locallyIntegrable hpq.le).sub ((Lp.memLp vr).locallyIntegrable hpr.le))
      hcont_diff hint_diff fun φ hφ ↦ ?_
    · exact hdiff.mono fun _ hx ↦ sub_eq_zero.mp hx
    · let ψ : 𝓢(Euclid3, ℂ) := lam • realTestToSchwartz hφ - Δ (realTestToSchwartz hφ)
      have hψ (x : Euclid3) : ψ x = lam * (φ x : ℂ) -
          ∑ k : Fin 3,
            (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ) := by
        simp [ψ, realTestToSchwartz_apply, laplacian_realTestToSchwartz]
      have hf_eq : ∫ x : Euclid3, (hfq.toLp f) x * (φ x : ℂ) =
          ∫ x : Euclid3, (hfr.toLp f) x * (φ x : ℂ) :=
        integral_congr_ae <| by
          filter_upwards [hfq.coeFn_toLp, hfr.coeFn_toLp] with x h1 h2; rw [h1, h2]
      have hq_pde := wholeSpaceResBase_distributional_pde hq hlam (hfq.toLp f) hφ
      have hr_pde := wholeSpaceResBase_distributional_pde hr hlam (hfr.toLp f) hφ
      simp_rw [← hψ] at hq_pde hr_pde ⊢
      have hi1 := (norm_integral_mul_le_lpNorm_mul hq (Lp.memLp vq) (ψ.memLp _ volume)).1
      have hi2 := (norm_integral_mul_le_lpNorm_mul hr (Lp.memLp vr) (ψ.memLp _ volume)).1
      have hsub : (fun x : Euclid3 ↦ (vq x - vr x) * ψ x) =
          fun x ↦ vq x * ψ x - vr x * ψ x := by ext x; ring
      rw [hsub, integral_sub hi1 hi2, hq_pde, hr_pde, hf_eq, sub_self]
  have hwdq := wholeSpaceRes_weak_derivs hq hlam (hfq.toLp f)
  have hwdr := wholeSpaceRes_weak_derivs hr hlam (hfr.toLp f)
  refine ⟨hbase, fun k ↦ ?_, fun k l ↦ ?_⟩
  · have h1 := (hwdq.1 k).congr_ae (by simpa [Measure.restrict_univ] using hbase) EventuallyEq.rfl
    simpa [Measure.restrict_univ] using h1.ae_eq isOpen_univ (hwdr.1 k)
  · have h1 :=
      (hwdq.2.1 k l).congr_ae (by simpa [Measure.restrict_univ] using hbase) EventuallyEq.rfl
    simpa [Measure.restrict_univ] using h1.ae_eq isOpen_univ (hwdr.2.1 k l)

/-- **Whole-space scalar $W^{2,q}$ representation and $\lambda$-uniform a priori estimate**. -/
theorem exists_wholeSpace_scalar_apriori {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)] :
    let hp : (1 : ℝ≥0∞) < ENNReal.ofReal q :=
      ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hq)).mpr hq
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℂ) (hlam : 0 < lam.re)
      (v : Euclid3 → ℂ) (Dv : Fin 3 → Euclid3 → ℂ)
      (D2v : Fin 3 → Fin 3 → Euclid3 → ℂ) (f : Euclid3 → ℂ)
      (hf : MemLp f (ENNReal.ofReal q) (volume : Measure Euclid3)),
      (∀ k, HasComplexMultiIndexWeakDeriv Set.univ (unitMultiIndex k) v (Dv k)) →
      (∀ k l, HasComplexMultiIndexWeakDeriv Set.univ (unitMultiIndex k + unitMultiIndex l)
        v (D2v k l)) →
      MemLp v (ENNReal.ofReal q) (volume : Measure Euclid3) →
      (∀ k, MemLp (Dv k) (ENNReal.ofReal q) (volume : Measure Euclid3)) →
      (∀ k l, MemLp (D2v k l) (ENNReal.ofReal q) (volume : Measure Euclid3)) →
      f =ᵐ[volume] (fun x ↦ lam * v x - ∑ k : Fin 3, D2v k k x) →
      v =ᵐ[volume] wholeSpaceResBase hp ENNReal.ofReal_ne_top hlam (hf.toLp f) ∧
      (∀ k, Dv k =ᵐ[volume]
        wholeSpaceResGrad hp ENNReal.ofReal_ne_top hlam k (hf.toLp f)) ∧
      (∀ k l, D2v k l =ᵐ[volume]
        wholeSpaceResHess hp ENNReal.ofReal_ne_top hlam k l (hf.toLp f)) ∧
      ‖lam‖ * lpNorm v (ENNReal.ofReal q) volume +
        Real.sqrt ‖lam‖ * ∑ k : Fin 3, lpNorm (Dv k) (ENNReal.ofReal q) volume +
        ∑ k : Fin 3, ∑ l : Fin 3, lpNorm (D2v k l) (ENNReal.ofReal q) volume ≤
        C * lpNorm f (ENNReal.ofReal q) volume := by
  intro hp
  obtain ⟨C₀, hC₀pos, hRes, _⟩ := exists_wholeSpaceRes_opNorm_le hp ENNReal.ofReal_ne_top
  refine ⟨13 * C₀, by positivity,
    fun lam hlam v Dv D2v f hf hDv hD2v hv hDv_lp hD2v_lp hf_eq ↦ ?_⟩
  set vR := wholeSpaceResBase hp ENNReal.ofReal_ne_top hlam (hf.toLp f)
  have hv_eq : v =ᵐ[volume] vR := by
    have hdiff_eq : (fun x ↦ v x - vR x) =ᵐ[volume] 0 := by
      refine ae_eq_zero_of_distributional_resolvent_univ hq hlam
        (hv.sub (Lp.memLp vR)) fun φ hφ ↦ ?_
      let ψ : 𝓢(Euclid3, ℂ) := lam • realTestToSchwartz hφ - Δ (realTestToSchwartz hφ)
      have hψ_eq (x : Euclid3) : ψ x = lam * (φ x : ℂ) -
          ∑ k : Fin 3,
            (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ) := by
        simp [ψ, realTestToSchwartz_apply, laplacian_realTestToSchwartz]
      have hv_pde : ∫ x : Euclid3, v x * ψ x = ∫ x : Euclid3, f x * (φ x : ℂ) := by
        have hint_v (g : Euclid3 → ℝ) (hg : IsSmoothCompactSupportedOn Set.univ g) :
            Integrable (fun x : Euclid3 ↦ v x * (g x : ℂ)) volume :=
          (norm_integral_mul_le_lpNorm_mul hq hv ((realTestToSchwartz hg).memLp _ volume)).1
        have hint_d2 (k : Fin 3) :
            Integrable (fun x : Euclid3 ↦ D2v k k x * (φ x : ℂ)) volume :=
          (norm_integral_mul_le_lpNorm_mul hq (hD2v_lp k k)
            ((realTestToSchwartz hφ).memLp _ volume)).1
        have hpair (k : Fin 3) : ∫ x : Euclid3,
            v x * (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ) =
            ∫ x : Euclid3, D2v k k x * (φ x : ℂ) := by
          have hp' := (hD2v k k).setIntegral_mul_eq hφ
          have habs : multiIndexAbs (unitMultiIndex k + unitMultiIndex k) = 2 := by
            simp [multiIndexAbs, Finset.sum_add_distrib, unitMultiIndex]
          simpa [Measure.restrict_univ, habs] using hp'
        simp_rw [hψ_eq]
        rw [show (fun x ↦ v x * (lam * (φ x : ℂ) - ∑ k : Fin 3,
              (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ))) =
            fun x ↦ lam * (v x * (φ x : ℂ)) - ∑ k : Fin 3,
              v x * (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ) by
              ext x; simp only [mul_sub, Finset.mul_sum]; ring,
          integral_sub ((hint_v φ hφ).const_mul lam)
            (integrable_finsetSum _ fun k _ ↦ hint_v _ (hφ.multiIndexPartialDeriv _)),
          integral_const_mul,
          integral_finsetSum _ fun k _ ↦ hint_v _ (hφ.multiIndexPartialDeriv _)]
        simp_rw [hpair]
        rw [← integral_const_mul, ← integral_finsetSum _ fun k _ ↦ hint_d2 k,
          ← integral_sub ((hint_v φ hφ).const_mul lam)
            (integrable_finsetSum _ fun k _ ↦ hint_d2 k)]
        refine integral_congr_ae (hf_eq.mono fun x hx ↦ ?_)
        dsimp only; rw [hx]; simp only [sub_mul, Finset.sum_mul]; ring
      have hvR_pde : ∫ x : Euclid3, vR x * ψ x = ∫ x : Euclid3, f x * (φ x : ℂ) := by
        simp_rw [hψ_eq]
        exact (wholeSpaceResBase_distributional_pde hq hlam (hf.toLp f) hφ).trans
          (integral_congr_ae (hf.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx]))
      have hi1 := (norm_integral_mul_le_lpNorm_mul hq hv (ψ.memLp _ volume)).1
      have hi2 := (norm_integral_mul_le_lpNorm_mul hq (Lp.memLp vR) (ψ.memLp _ volume)).1
      simp_rw [← hψ_eq]
      rw [show (fun x ↦ (v x - vR x) * ψ x) = fun x ↦ v x * ψ x - vR x * ψ x by ext x; ring,
        integral_sub hi1 hi2, hv_pde, hvR_pde, sub_self]
    exact hdiff_eq.mono fun _ hx ↦ sub_eq_zero.mp hx
  have hwdR := wholeSpaceRes_weak_derivs hq hlam (hf.toLp f)
  have hDv_eq (k : Fin 3) : Dv k =ᵐ[volume]
      wholeSpaceResGrad hp ENNReal.ofReal_ne_top hlam k (hf.toLp f) := by
    have h1 := (hDv k).congr_ae (by simpa [Measure.restrict_univ] using hv_eq) EventuallyEq.rfl
    simpa [Measure.restrict_univ] using h1.ae_eq isOpen_univ (hwdR.1 k)
  have hD2v_eq (k l : Fin 3) : D2v k l =ᵐ[volume]
      wholeSpaceResHess hp ENNReal.ofReal_ne_top hlam k l (hf.toLp f) := by
    have h1 := (hD2v k l).congr_ae (by simpa [Measure.restrict_univ] using hv_eq) EventuallyEq.rfl
    simpa [Measure.restrict_univ] using h1.ae_eq isOpen_univ (hwdR.2.1 k l)
  refine ⟨hv_eq, hDv_eq, hD2v_eq, ?_⟩
  obtain ⟨hb0, hb1, hb2⟩ := hRes lam hlam
  have hnf : ‖hf.toLp f‖ = lpNorm f (ENNReal.ofReal q) volume := by
    rw [Lp.norm_def, ← toReal_eLpNorm, eLpNorm_congr_ae hf.coeFn_toLp]
  have hlp_base : ‖lam‖ * lpNorm v (ENNReal.ofReal q) volume ≤
      C₀ * lpNorm f (ENNReal.ofReal q) volume := by
    rw [← toReal_eLpNorm, eLpNorm_congr_ae hv_eq, ← Lp.norm_def]
    calc ‖lam‖ * ‖vR‖
        ≤ ‖lam‖ * (‖wholeSpaceResBase hp ENNReal.ofReal_ne_top hlam‖ * ‖hf.toLp f‖) :=
          mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)
      _ = (‖lam‖ * ‖wholeSpaceResBase hp ENNReal.ofReal_ne_top hlam‖) *
            lpNorm f (ENNReal.ofReal q) volume := by rw [hnf]; ring
      _ ≤ C₀ * lpNorm f (ENNReal.ofReal q) volume :=
          mul_le_mul_of_nonneg_right hb0 ENNReal.toReal_nonneg
  have hlp_grad (k : Fin 3) : Real.sqrt ‖lam‖ * lpNorm (Dv k) (ENNReal.ofReal q) volume ≤
      C₀ * lpNorm f (ENNReal.ofReal q) volume := by
    rw [← toReal_eLpNorm, eLpNorm_congr_ae (hDv_eq k), ← Lp.norm_def]
    calc Real.sqrt ‖lam‖ * ‖wholeSpaceResGrad hp ENNReal.ofReal_ne_top hlam k (hf.toLp f)‖
        ≤ Real.sqrt ‖lam‖ *
            (‖wholeSpaceResGrad hp ENNReal.ofReal_ne_top hlam k‖ * ‖hf.toLp f‖) :=
          mul_le_mul_of_nonneg_left (le_opNorm _ _) (Real.sqrt_nonneg _)
      _ = (Real.sqrt ‖lam‖ * ‖wholeSpaceResGrad hp ENNReal.ofReal_ne_top hlam k‖) *
            lpNorm f (ENNReal.ofReal q) volume := by rw [hnf]; ring
      _ ≤ C₀ * lpNorm f (ENNReal.ofReal q) volume :=
          mul_le_mul_of_nonneg_right (hb1 k) ENNReal.toReal_nonneg
  have hlp_hess (k l : Fin 3) : lpNorm (D2v k l) (ENNReal.ofReal q) volume ≤
      C₀ * lpNorm f (ENNReal.ofReal q) volume := by
    rw [← toReal_eLpNorm, eLpNorm_congr_ae (hD2v_eq k l), ← Lp.norm_def]
    calc ‖wholeSpaceResHess hp ENNReal.ofReal_ne_top hlam k l (hf.toLp f)‖
        ≤ ‖wholeSpaceResHess hp ENNReal.ofReal_ne_top hlam k l‖ * ‖hf.toLp f‖ :=
          le_opNorm _ _
      _ ≤ C₀ * lpNorm f (ENNReal.ofReal q) volume := by
          rw [hnf]; exact mul_le_mul_of_nonneg_right (hb2 k l) ENNReal.toReal_nonneg
  have hs1 : Real.sqrt ‖lam‖ * ∑ k : Fin 3, lpNorm (Dv k) (ENNReal.ofReal q) volume ≤
      3 * (C₀ * lpNorm f (ENNReal.ofReal q) volume) := by
    rw [Finset.mul_sum, Fin.sum_univ_three]
    linarith [hlp_grad 0, hlp_grad 1, hlp_grad 2]
  have hs2 : ∑ k : Fin 3, ∑ l : Fin 3, lpNorm (D2v k l) (ENNReal.ofReal q) volume ≤
      9 * (C₀ * lpNorm f (ENNReal.ofReal q) volume) := by
    have hinner (k : Fin 3) : ∑ l : Fin 3, lpNorm (D2v k l) (ENNReal.ofReal q) volume ≤
        3 * (C₀ * lpNorm f (ENNReal.ofReal q) volume) := by
      rw [Fin.sum_univ_three]; linarith [hlp_hess k 0, hlp_hess k 1, hlp_hess k 2]
    rw [Fin.sum_univ_three]; linarith [hinner 0, hinner 1, hinner 2]
  linarith

/-- Log-convexity $L^p$ interpolation between $L^2$ and $L^r$ on $\mathbb{R}^3$. -/
private lemma lpNorm_inter_le {p r : ℝ} (hp : 1 < p) (hr : 1 < r)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hinv : p⁻¹ = θ * (2 : ℝ)⁻¹ + (1 - θ) * r⁻¹)
    {f : Euclid3 → ℂ} (hf2 : MemLp f 2 (volume : Measure Euclid3))
    (hfr : MemLp f (ENNReal.ofReal r) (volume : Measure Euclid3)) :
    lpNorm f (ENNReal.ofReal p) (volume : Measure Euclid3) ≤
      (lpNorm f 2 (volume : Measure Euclid3)) ^ θ *
        (lpNorm f (ENNReal.ofReal r) (volume : Measure Euclid3)) ^ (1 - θ) := by
  have h1θ : 0 < 1 - θ := by linarith
  have ha : 1 < 2 / (p * θ) := by
    have hlt : p * θ * (2 : ℝ)⁻¹ < 1 := by
      have h1 : 0 < (1 - θ) * r⁻¹ := by positivity
      have h2 : p * (θ * (2 : ℝ)⁻¹ + (1 - θ) * r⁻¹) = 1 := by
        rw [← hinv]; field_simp [show p ≠ 0 by linarith]
      nlinarith [show 0 < p * ((1 - θ) * r⁻¹) by positivity]
    rw [one_lt_div (by positivity)]; linarith
  have hconj : (2 / (p * θ)).HolderConjugate (r / (p * (1 - θ))) := by
    rw [Real.holderConjugate_iff]
    refine ⟨ha, ?_⟩
    rw [inv_div, inv_div]
    have hmul : p * (θ * (2 : ℝ)⁻¹ + (1 - θ) * r⁻¹) = 1 := by
      rw [← hinv]; field_simp [show p ≠ 0 by linarith]
    calc p * θ / 2 + p * (1 - θ) / r = p * (θ * (2 : ℝ)⁻¹ + (1 - θ) * r⁻¹) := by ring
      _ = 1 := hmul
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hlint : ∫⁻ x : Euclid3, ‖f x‖ₑ ^ p ≤
      (∫⁻ x : Euclid3, ‖f x‖ₑ ^ (2 : ℝ)) ^ (p * θ / 2) *
        (∫⁻ x : Euclid3, ‖f x‖ₑ ^ r) ^ (p * (1 - θ) / r) := by
    have hpow : (fun x : Euclid3 ↦ ‖f x‖ₑ ^ p) =
        fun x ↦ ‖f x‖ₑ ^ (p * θ) * ‖f x‖ₑ ^ (p * (1 - θ)) := by
      ext x
      rw [← ENNReal.rpow_add_of_nonneg (p * θ) (p * (1 - θ)) (by positivity) (by positivity)]
      congr 1; ring
    rw [hpow]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
      (hf2.aestronglyMeasurable.eNorm.pow_const _)
      (hf2.aestronglyMeasurable.eNorm.pow_const _)).trans_eq ?_
    congr 1
    · rw [one_div, inv_div]
      congr 1; refine lintegral_congr fun x ↦ ?_
      rw [← ENNReal.rpow_mul]; congr 1; field_simp [hp0.ne', hθ0.ne']
    · rw [one_div, inv_div]
      congr 1; refine lintegral_congr fun x ↦ ?_
      rw [← ENNReal.rpow_mul]; congr 1; field_simp [hp0.ne', h1θ.ne']
  have heLp : eLpNorm f (ENNReal.ofReal p) volume ≤
      (eLpNorm f 2 volume) ^ θ * (eLpNorm f (ENNReal.ofReal r) volume) ^ (1 - θ) := by
    have hp_ne : ENNReal.ofReal p ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
    have hr_ne : ENNReal.ofReal r ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
    have hmeas := hf2.aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top hmeas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_ne ENNReal.ofReal_ne_top hmeas,
      ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal hr0.le,
      show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num]
    calc (∫⁻ x : Euclid3, ‖f x‖ₑ ^ p) ^ (1 / p)
        ≤ ((∫⁻ x : Euclid3, ‖f x‖ₑ ^ (2 : ℝ)) ^ (p * θ / 2) *
            (∫⁻ x : Euclid3, ‖f x‖ₑ ^ r) ^ (p * (1 - θ) / r)) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hlint (by positivity)
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          congr 2 <;> field_simp [hp0.ne', hr0.ne']
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm,
    ENNReal.toReal_rpow, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hθ0.le hf2.eLpNorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg h1θ.le hfr.eLpNorm_ne_top)) heLp

/-- **Harmonic $L^q(\mathbb{R}^3)$ Liouville Theorem**: any $h \in L^q(\mathbb{R}^3; \mathbb{C})$
($1 < q < \infty$) satisfying $\int h \cdot \Delta \varphi = 0$ for all
$\varphi \in C_c^\infty(\mathbb{R}^3; \mathbb{R})$ vanishes almost everywhere. -/
theorem ae_eq_zero_of_harmonic_memLp {q : ℝ} (hq : 1 < q) {h : Euclid3 → ℂ}
    (hh : MemLp h (ENNReal.ofReal q) (volume : Measure Euclid3))
    (hharm : ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Set.univ φ →
      ∫ x : Euclid3, h x *
        ∑ k : Fin 3,
          (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ) = 0) :
    h =ᵐ[volume] 0 := by
  have hSch : ∀ φ : 𝓢(Euclid3, ℂ), ∫ x : Euclid3, h x * (Δ φ) x = 0 := fun φ ↦ by
    simpa only [SchwartzMap.laplacianCLM_eq] using integral_mul_schwartz_eq_zero_of_real_cc
      (L := LineDeriv.laplacianCLM ℂ Euclid3 𝓢(Euclid3, ℂ))
      (continuous_integral_mul_schwartz hq hh)
      (fun η ↦ (norm_integral_mul_le_lpNorm_mul hq hh (η.memLp _ volume)).1)
      (fun ψ hψ ↦ by
        simpa only [SchwartzMap.laplacianCLM_eq, laplacian_realTestToSchwartz] using hharm ψ hψ)
      φ
  obtain ⟨_, _, hq'⟩ := holderConjugate_of_one_lt hq
  set p := q / (q - 1)
  have hL2_sq (g : Lp ℂ 2 (volume : Measure Euclid3)) :
      ‖g‖ = Real.sqrt (∫ x : Euclid3, ‖g x‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg g)]; congr 1
    rw [← RCLike.ofReal_inj (K := ℂ), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K,
      L2.inner_def, ← integral_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp
  have hAll : ∀ η : 𝓢(Euclid3, ℂ), ∫ x : Euclid3, h x * η x = 0 := by
    intro η
    let w (n : ℕ) : 𝓢(Euclid3, ℂ) :=
      ((1 / ((n : ℝ) + 1)) : ℝ) •
        SchwartzMap.laplacianResolvent (E := Euclid3) (G := ℂ) (1 / ((n : ℝ) + 1)) η
    have hw_eq (n : ℕ) :
        ∫ x : Euclid3, h x * η x = ∫ x : Euclid3, h x * w n x := by
      have hc : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hid := SchwartzMap.neg_laplacian_laplacianResolvent_add_smul hc η
      set r := SchwartzMap.laplacianResolvent (E := Euclid3) (G := ℂ) (1 / ((n : ℝ) + 1)) η
      have h1 := (norm_integral_mul_le_lpNorm_mul hq hh ((Δ r).memLp _ volume)).1
      have h2 := (norm_integral_mul_le_lpNorm_mul hq hh ((w n).memLp _ volume)).1
      have hfn : (fun x : Euclid3 ↦ h x * η x) =
          fun x ↦ h x * w n x - h x * (Δ r) x := by
        ext x
        have hx := congrArg (fun f : 𝓢(Euclid3, ℂ) ↦ f x) hid
        change -(Δ r) x + w n x = η x at hx
        rw [← hx]; ring
      rw [hfn, integral_sub h2 h1, hSch r, sub_zero]
    have hw_L2 :
        Tendsto (fun n : ℕ ↦ lpNorm (w n) 2 (volume : Measure Euclid3)) atTop (𝓝 0) := by
      let ratio (n : ℕ) (ξ : Euclid3) : ℝ :=
        (1 / ((n : ℝ) + 1)) / (1 / ((n : ℝ) + 1) + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)
      have hcont_r (n : ℕ) : Continuous (ratio n) :=
        continuous_const.div
          (continuous_const.add (continuous_const.mul (continuous_norm.pow 2)))
          fun ξ ↦ ne_of_gt (by positivity)
      have hsq : Tendsto (fun n : ℕ ↦ ∫ ξ : Euclid3,
          (ratio n ξ) ^ 2 * ‖(𝓕 η) ξ‖ ^ 2) atTop (𝓝 0) := by
        rw [show (0 : ℝ) = ∫ _ : Euclid3, (0 : ℝ) by simp]
        refine tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖(𝓕 η) ξ‖ ^ 2)
          (fun n ↦ (((hcont_r n).pow 2).mul
            ((𝓕 η).continuous.norm.pow 2)).aestronglyMeasurable)
          ((𝓕 η).memLp 2 volume |>.integrable_norm_pow (by norm_num))
          (fun n ↦ Eventually.of_forall fun ξ ↦ ?_)
          ((Measure.ae_ne (volume : Measure Euclid3) 0).mono fun ξ hξ ↦ ?_)
        · rw [Real.norm_of_nonneg (by positivity)]
          have hc : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          have hr0 : 0 ≤ ratio n ξ := by dsimp only [ratio]; positivity
          have hr1 : ratio n ξ ≤ 1 := by
            dsimp only [ratio]; rw [div_le_one (by positivity)]; linarith [sq_nonneg ‖ξ‖,
              show (0 : ℝ) ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 by positivity]
          have hr2 : ratio n ξ ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg ‖(𝓕 η) ξ‖]
        · have hξ2 : 0 < 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by
            have := norm_pos_iff.mpr hξ; positivity
          have ht : Tendsto (fun n : ℕ ↦ ratio n ξ) atTop (𝓝 0) := by
            have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            have hdiv : Tendsto
                (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) /
                  (1 / ((n : ℝ) + 1) + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))
                atTop (𝓝 (0 / (0 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))) :=
              h0.div (h0.add tendsto_const_nhds) (by linarith)
            simpa [ratio] using hdiv
          simpa using (ht.pow 2).mul tendsto_const_nhds
      have hrel (n : ℕ) : lpNorm (w n) 2 (volume : Measure Euclid3) =
          Real.sqrt (∫ ξ : Euclid3, (ratio n ξ) ^ 2 * ‖(𝓕 η) ξ‖ ^ 2) := by
        set c : ℝ := 1 / ((n : ℝ) + 1)
        have hc : 0 < c := by positivity
        let invR : Euclid3 → ℝ := fun ξ ↦ ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 + c)⁻¹
        have htemp : invR.HasTemperateGrowth :=
          TauCeti.hasTemperateGrowth_inv_mul_norm_sq_add (by positivity) hc
        have htg : (fun ξ : Euclid3 ↦ (invR ξ : ℂ)).HasTemperateGrowth :=
          Complex.hasTemperateGrowth_ofReal.comp htemp
        set r := SchwartzMap.laplacianResolvent (E := Euclid3) (G := ℂ) c η
        have hw_toLp : (w n).toLp 2 volume = c • r.toLp 2 volume := by
          exact (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure Euclid3)).map_smul c r
        have hr_norm : ‖r.toLp 2 volume‖ =
            ‖(SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (invR ξ : ℂ)) (𝓕 η)).toLp 2
              volume‖ := by
          have hr_eq :
              r = SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (invR ξ : ℂ)) η := by
            dsimp only [r]
            rw [SchwartzMap.laplacianResolvent_eq_fourierMultiplierCLM hc η]
            simp only [SchwartzMap.fourierMultiplierCLM_apply]
            congr 1; ext ξ
            rw [SchwartzMap.smulLeftCLM_apply_apply htemp,
              SchwartzMap.smulLeftCLM_apply_apply htg,
              Complex.real_smul, smul_eq_mul]
          rw [hr_eq, SchwartzMap.norm_toLp_fourierMultiplierCLM_eq htg η, Lp.norm_def,
            eLpNorm_congr_ae ((SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (invR ξ : ℂ))
              (𝓕 η)).coeFn_toLp 2 volume)]
          congr 2; ext ξ
          rw [SchwartzMap.smulLeftCLM_apply_apply htg]
        rw [← toReal_eLpNorm, ← eLpNorm_congr_ae ((w n).coeFn_toLp 2 volume), ← Lp.norm_def,
          hw_toLp, norm_smul, Real.norm_of_nonneg hc.le, hr_norm, hL2_sq,
          ← Real.sqrt_sq hc.le, ← Real.sqrt_mul (sq_nonneg c), ← integral_const_mul]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [(SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (invR ξ : ℂ))
          (𝓕 η)).coeFn_toLp 2 volume] with ξ hξ
        rw [hξ, SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, norm_mul, mul_pow,
          Complex.norm_real, Real.norm_of_nonneg (by dsimp only [invR]; positivity), ← mul_assoc]
        congr 1
        dsimp only [invR, ratio, c]
        have hd : 0 < 1 / ((n : ℝ) + 1) + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
        field_simp [hd.ne']; ring
      simp_rw [hrel]
      simpa using hsq.sqrt
    have hw_Lp :
        Tendsto (fun n : ℕ ↦ lpNorm (w n) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
      have hw_r_bd (r : ℝ) (hr : 1 < r) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
          lpNorm (w n) (ENNReal.ofReal r) (volume : Measure Euclid3) ≤ B := by
        have : Fact (1 ≤ ENNReal.ofReal r) := ⟨(ofReal_q_gt_one hr).le⟩
        obtain ⟨C₀, hC₀pos, hRes, _⟩ :=
          exists_wholeSpaceRes_opNorm_le (ofReal_q_gt_one hr) ENNReal.ofReal_ne_top
        refine ⟨C₀ * lpNorm η (ENNReal.ofReal r) volume,
          mul_nonneg hC₀pos.le ENNReal.toReal_nonneg, fun n ↦ ?_⟩
        set c : ℝ := 1 / ((n : ℝ) + 1)
        have hc : 0 < c := by positivity
        have hce : (0 : ℝ) < (c : ℂ).re := by simpa using hc
        set T := wholeSpaceResBase (ofReal_q_gt_one hr) ENNReal.ofReal_ne_top hce
        have hwn_eq : (w n).toLp 2 volume =
            (c : ℂ) • Lp.fourierMultiplierCLM ℂ
              ((memLp_top_resBaseSym hce).toLp (resBaseSym (c : ℂ))) (η.toLp 2 volume) := by
          have h1 : (w n).toLp 2 volume =
              Lp.fourierMultiplierCLM ℂ
                ((c : ℂ) • (memLp_top_resBaseSym hce).toLp (resBaseSym (c : ℂ)))
                (η.toLp 2 volume) := by
            refine SchwartzMap.toLp_eq_fourierMultiplierCLM_of_fourier_eq_smul
              (m := (c : ℂ) • (memLp_top_resBaseSym hce).toLp (resBaseSym (c : ℂ)))
              (m' := fun ξ ↦ (c : ℂ) * resBaseSym (c : ℂ) ξ) ?_ fun ξ ↦ ?_
            · filter_upwards [Lp.coeFn_smul (c : ℂ)
                ((memLp_top_resBaseSym hce).toLp (resBaseSym (c : ℂ))),
                (memLp_top_resBaseSym hce).coeFn_toLp] with ξ h1 h2
              rw [h1, Pi.smul_apply, smul_eq_mul, h2]
            · have htemp := TauCeti.hasTemperateGrowth_inv_mul_norm_sq_add (E := Euclid3)
                (a := (2 * Real.pi) ^ 2) (by positivity) hc
              have hFsmul : 𝓕 (w n) = c • 𝓕 (SchwartzMap.laplacianResolvent
                  (E := Euclid3) (G := ℂ) c η) :=
                (FourierTransform.fourierCLE ℝ 𝓢(Euclid3, ℂ)).map_smul c _
              rw [hFsmul, smul_apply,
                SchwartzMap.laplacianResolvent_eq_fourierMultiplierCLM hc η,
                SchwartzMap.fourierMultiplierCLM_apply,
                FourierTransform.fourier_fourierInv_eq,
                SchwartzMap.smulLeftCLM_apply_apply htemp,
                Complex.real_smul, Complex.real_smul, smul_eq_mul, ← mul_assoc]
              congr 1; simp only [resBaseSym]
              have hden := lam_add_four_pi_sq_ne_zero hce ξ
              push_cast; field_simp [hden]; ring
          rw [h1, Lp.fourierMultiplierCLM_smul, smul_apply]
        have hwn_lp : (w n).toLp (ENNReal.ofReal r) volume =
            (c : ℂ) • T (η.toLp (ENNReal.ofReal r) volume) := by
          apply Lp.ext
          filter_upwards [(w n).coeFn_toLp (ENNReal.ofReal r) volume,
            (w n).coeFn_toLp 2 volume,
            Lp.coeFn_smul (c : ℂ) (T (η.toLp (ENNReal.ofReal r) volume)),
            wholeSpaceResBase_schwartz (ofReal_q_gt_one hr) ENNReal.ofReal_ne_top hce η,
            Lp.coeFn_smul (c : ℂ) (Lp.fourierMultiplierCLM ℂ
              ((memLp_top_resBaseSym hce).toLp (resBaseSym (c : ℂ))) (η.toLp 2 volume))]
            with x h1 h2 h3 h4 h5
          have hx2 : (w n).toLp 2 volume x =
              ((c : ℂ) • Lp.fourierMultiplierCLM ℂ
                ((memLp_top_resBaseSym hce).toLp (resBaseSym (c : ℂ))) (η.toLp 2 volume)) x :=
            congrArg (fun g : Lp ℂ 2 volume ↦ g x) hwn_eq
          rw [h1, ← h2, hx2, h5, h3, Pi.smul_apply, Pi.smul_apply, h4]
        rw [← toReal_eLpNorm, ← eLpNorm_congr_ae ((w n).coeFn_toLp (ENNReal.ofReal r) volume),
          ← Lp.norm_def, hwn_lp, norm_smul]
        calc ‖(c : ℂ)‖ * ‖T (η.toLp (ENNReal.ofReal r) volume)‖
            ≤ ‖(c : ℂ)‖ * (‖T‖ * ‖η.toLp (ENNReal.ofReal r) volume‖) :=
              mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)
          _ = (‖(c : ℂ)‖ * ‖T‖) * lpNorm η (ENNReal.ofReal r) volume := by
              rw [Lp.norm_def, ← toReal_eLpNorm, eLpNorm_congr_ae (η.coeFn_toLp _ volume)]; ring
          _ ≤ C₀ * lpNorm η (ENNReal.ofReal r) volume :=
              mul_le_mul_of_nonneg_right (hRes (c : ℂ) hce).1 ENNReal.toReal_nonneg
      have hinterp (r θ : ℝ) (hr1 : 1 < r) (hθ0 : 0 < θ) (hθ1 : θ < 1)
          (hinv : p⁻¹ = θ * (2 : ℝ)⁻¹ + (1 - θ) * r⁻¹) :
          Tendsto (fun n : ℕ ↦ lpNorm (w n) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
        obtain ⟨B, hB0, hB⟩ := hw_r_bd r hr1
        refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
          (fun n ↦ (lpNorm_inter_le hq' hr1 hθ0 hθ1 hinv ((w n).memLp 2 volume)
            ((w n).memLp _ volume)).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow ENNReal.toReal_nonneg (hB n) (by linarith))
              (Real.rpow_nonneg ENNReal.toReal_nonneg _))) ?_
        simpa [Real.zero_rpow hθ0.ne'] using
          (hw_L2.rpow_const (Or.inr hθ0.le)).mul_const (B ^ (1 - θ))
      rcases lt_trichotomy p 2 with hp2 | hp2 | hp2
      · set r : ℝ := (1 + p) / 2
        have hr1 : 1 < r := by dsimp only [r]; linarith
        have hrp : r < p := by dsimp only [r]; linarith
        set θ : ℝ := (r⁻¹ - p⁻¹) / (r⁻¹ - (2 : ℝ)⁻¹)
        have hden : 0 < r⁻¹ - (2 : ℝ)⁻¹ :=
          sub_pos.mpr (inv_strictAnti₀ (by linarith) (by linarith))
        refine hinterp r θ hr1
          (div_pos (sub_pos.mpr (inv_strictAnti₀ (by linarith) hrp)) hden)
          ((div_lt_one hden).mpr (sub_lt_sub_left (inv_strictAnti₀ (by linarith) hp2) _)) ?_
        have hr0 : r ≠ 0 := by linarith
        have hp0 : p ≠ 0 := by linarith
        have h2r : 2 - r ≠ 0 := by linarith
        dsimp only [θ]; field_simp [hden.ne', hr0, hp0, h2r]; ring
      · simpa [hp2, ENNReal.ofReal_ofNat] using hw_L2
      · set r : ℝ := p + 1
        have hr1 : 1 < r := by dsimp only [r]; linarith
        set θ : ℝ := (p⁻¹ - r⁻¹) / ((2 : ℝ)⁻¹ - r⁻¹)
        have hden : 0 < (2 : ℝ)⁻¹ - r⁻¹ :=
          sub_pos.mpr (inv_strictAnti₀ (by norm_num) (by linarith))
        refine hinterp r θ hr1
          (div_pos (sub_pos.mpr (inv_strictAnti₀ (by linarith) (by linarith))) hden)
          ((div_lt_one hden).mpr (sub_lt_sub_right (inv_strictAnti₀ (by norm_num) hp2) _)) ?_
        have hr0 : r ≠ 0 := by linarith
        have hp0 : p ≠ 0 := by linarith
        have hr2 : r - 2 ≠ 0 := by linarith
        dsimp only [θ]; field_simp [hden.ne', hr0, hp0, hr2]; ring
    have hnorm0 : ‖∫ x : Euclid3, h x * η x‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds
        (by simpa using hw_Lp.const_mul (lpNorm h (ENNReal.ofReal q) volume)) fun n ↦ ?_
      rw [hw_eq n]
      exact (norm_integral_mul_le_lpNorm_mul hq hh ((w n).memLp _ volume)).2
    exact norm_eq_zero.mp hnorm0
  have hh_loc : LocallyIntegrable h (volume : Measure Euclid3) :=
    hh.locallyIntegrable (ofReal_q_gt_one hq).le
  have hzero := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hh_loc.locallyIntegrableOn Set.univ) fun φ hφ_cd hφ_cs _ ↦ by
      have hφ : IsSmoothCompactSupportedOn Set.univ φ := ⟨hφ_cs, hφ_cd, subset_univ _⟩
      simpa only [realTestToSchwartz_apply, Complex.real_smul, mul_comm] using
        hAll (realTestToSchwartz hφ)
  exact hzero.mono fun x hx ↦ hx (mem_univ x)

end WeakDerivAndUniqueness

end TauCeti.PDE
end
