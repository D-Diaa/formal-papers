module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2_1P1.ExpSchwartz
public import PaperLib.Analysis.MellinTransform.Plancherel
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.MellinTransform
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The $b$-Line Hardy–Sobolev Space $\mathrm{HS}_b^{2N, 2}(\mathbb{C})$ and the Mellin Isometry

This module defines the $b$-line Hardy–Sobolev Hilbert space $\mathrm{HS}_b^{2N, 2}(\mathbb{C})$
for $b \in \mathbb{R}$ and $N \in \mathbb{N}$ on the vertical line $\mathrm{Re}(s) = b$ with
respect to the canonical vertical measure `MeasureTheory.mellinVerticalMeasure` ($dy / (2\pi)$) and
Sobolev norms
$$\|\Phi\|_{\mathrm{HS}, b, k} = \left(\frac{1}{2\pi} \int_{-\infty}^{\infty}
  |\partial_s^k \Phi(b + i y)|^2 \, dy\right)^{1/2} \quad (0 \le k \le N),$$
and proves that the Mellin transform
$$\mathcal{M}(\phi)(s) = \int_0^\infty \phi(t) t^s \, \frac{dt}{t}$$
defined on $\mathcal{S}_E(\mathbb{R}_{>0})$ extends uniquely by continuity to a linear
isometric isomorphism
$$\mathcal{M}_{b, N} : W_b^{2N, 2}(\mathbb{R}_{>0}) \xrightarrow{\;\sim\;}
  \mathrm{HS}_b^{2N, 2}(\mathbb{C}).$$

## Main declarations

* `HardySobolev.rescaleToBLineEquiv`, `HardySobolev.bLineFourierEquiv`: unitary Fourier and
  vertical-line rescaling isomorphisms into `Lp ℂ 2 MeasureTheory.mellinVerticalMeasure`.
* `HardySobolev.BLineHardySobolev`: the $b$-line Hardy–Sobolev Hilbert space
  $\mathrm{HS}_b^{2N, 2}(\mathbb{C})$ with genuine `InnerProductSpace ℂ` and `CompleteSpace`
  instances, derivative projections `BLineHardySobolev.derivLp k`, and
  `BLineHardySobolev.norm_sq_eq_sum`.
* `HardySobolev.bLineMellinEquiv`: the linear isometric isomorphism
  $W_b^{2N, 2}(\mathbb{R}_{>0}) \simeq_{\ell i} \mathrm{HS}_b^{2N, 2}(\mathbb{C})$.
* `HardySobolev.coeFn_bLineMellinEquiv_expSchwartz` and
  `HardySobolev.coeFn_derivLp_bLineMellinEquiv_expSchwartz`: on every
  $\phi \in \mathcal{S}_E(\mathbb{R}_{>0})$, `bLineMellinEquiv b N` agrees a.e. with the
  classical Mellin transform $\mathcal{M}(\phi)(b + iy)$ and its $k$-th derivative
  $\partial_s^k \mathcal{M}(\phi)(b + iy)$ ($0 \le k \le N$).
* `HardySobolev.bLineHardySobolevUpperSubmodule`: the closed subspace
  $\mathrm{HS}_b^{2N, 2}(\mathbb{C}, (1/a, +\infty))$ equal to the closure of
  $\mathcal{M}(\mathcal{S}_E(\mathbb{R}_{>0}, (1/a, +\infty)))$ in
  $\mathrm{HS}_b^{2N, 2}(\mathbb{C})$, with isometric isomorphism
  `HardySobolev.bLineMellinUpperEquiv`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real SchwartzMap

open PaperLib.HardySobolev

namespace HardySobolev

/-! ### Normalized vertical-line measure $dy / (2\pi)$ and Fourier–Mellin rescaling -/

section VerticalLineMeasure

/-- The rescaling `y ↦ -y / (2π)` pushes `MeasureTheory.mellinVerticalMeasure` forward to
Lebesgue `volume`. -/
theorem measurePreserving_neg_div_two_pi :
    MeasurePreserving (fun y : ℝ ↦ -y / (2 * Real.pi)) mellinVerticalMeasure volume := by
  simpa only [Function.comp_def, neg_div] using
    (Measure.measurePreserving_neg volume).comp
      measurePreserving_div_two_pi_mellinVerticalMeasure

/-- The rescaling `η ↦ -(2π) * η` pushes Lebesgue `volume` forward to
`MeasureTheory.mellinVerticalMeasure`. -/
theorem measurePreserving_neg_mul_two_pi :
    MeasurePreserving (fun η : ℝ ↦ -(2 * Real.pi) * η) volume mellinVerticalMeasure := by
  simpa only [Function.comp_def, mul_neg, neg_mul] using
    measurePreserving_two_pi_mul_mellinVerticalMeasure.comp
      (Measure.measurePreserving_neg volume)

/-- Unitary isomorphism `Lp ℂ 2 volume ≃ₗᵢ[ℂ] Lp ℂ 2 mellinVerticalMeasure` sending $h(\eta)$ to
$y \mapsto h(-y / (2\pi))$. -/
def rescaleToBLineEquiv : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 mellinVerticalMeasure :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ measurePreserving_neg_div_two_pi
    measurePreserving_neg_mul_two_pi
    (ae_of_all _ fun η ↦ by
      dsimp only [Function.comp_apply, id_eq]
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
      field_simp [h2pi])

/-- Almost-everywhere evaluation formula for `rescaleToBLineEquiv h`. -/
theorem coeFn_rescaleToBLineEquiv (h : Lp ℂ 2 (volume : Measure ℝ)) :
    (rescaleToBLineEquiv h : ℝ → ℂ) =ᵐ[mellinVerticalMeasure]
      fun y ↦ h (-y / (2 * Real.pi)) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ measurePreserving_neg_div_two_pi
    measurePreserving_neg_mul_two_pi _ h

/-- Almost-everywhere evaluation formula for `rescaleToBLineEquiv.symm F`. -/
theorem coeFn_rescaleToBLineEquiv_symm (F : Lp ℂ 2 mellinVerticalMeasure) :
    (rescaleToBLineEquiv.symm F : ℝ → ℂ) =ᵐ[volume] fun η ↦ F (-(2 * Real.pi) * η) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ measurePreserving_neg_div_two_pi
    measurePreserving_neg_mul_two_pi _ F

/-- The $b$-line Fourier transform `bLineFourierEquiv : Lp ℂ 2 volume ≃ₗᵢ[ℂ]
Lp ℂ 2 mellinVerticalMeasure`, mapping $g(\xi)$ to $y \mapsto \int g(\xi) e^{i y \xi} \, d\xi$
(on $L^1 \cap L^2$). -/
def bLineFourierEquiv : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 mellinVerticalMeasure :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).trans rescaleToBLineEquiv

/-- Integral formula for `bLineFourierEquiv` on functions in
$L^1(\mathbb{R}) \cap L^2(\mathbb{R})$. -/
theorem coeFn_bLineFourierEquiv_of_integrable {g : ℝ → ℂ} (hg1 : Integrable g volume)
    (hg2 : MemLp g 2 volume) :
    (bLineFourierEquiv (hg2.toLp g) : ℝ → ℂ) =ᵐ[mellinVerticalMeasure]
      fun y ↦ ∫ ξ : ℝ, g ξ * Complex.exp (Complex.I * (y : ℂ) * (ξ : ℂ)) := by
  have h1 := coeFn_rescaleToBLineEquiv (Lp.fourierTransformₗᵢ ℝ ℂ (hg2.toLp g))
  have h2 := measurePreserving_neg_div_two_pi.quasiMeasurePreserving.ae_eq_comp
    (hg1.coeFn_fourier_toLp hg2)
  filter_upwards [h1, h2] with y hy1 hy2
  rw [bLineFourierEquiv, LinearIsometryEquiv.trans_apply, hy1]
  have hf_eq : (Lp.fourierTransformₗᵢ ℝ ℂ (hg2.toLp g) : ℝ → ℂ) (-y / (2 * Real.pi)) =
      𝓕 g (-y / (2 * Real.pi)) := hy2
  rw [hf_eq, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 2
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have harg : -2 * Real.pi * ξ * (-y / (2 * Real.pi)) = y * ξ := by
    field_simp [h2pi_ne]
  rw [harg]
  push_cast
  ring

end VerticalLineMeasure

/-! ### The $b$-line Hardy–Sobolev Hilbert space $\mathrm{HS}_b^{2N, 2}(\mathbb{C})$ -/

section BLineHardySobolevDef

/-- The $b$-line Hardy–Sobolev Hilbert space $\mathrm{HS}_b^{2N, 2}(\mathbb{C})$ of order $N$
along the vertical line $\mathrm{Re}(s) = b$.

An element $\Phi \in \mathrm{HS}_b^{2N, 2}(\mathbb{C})$ is a vertical-line $L^2$-function
`Φ.toLp : Lp ℂ 2 mellinVerticalMeasure` together with its $k$-th complex vertical-line
derivatives `Φ.derivLp k : Lp ℂ 2 mellinVerticalMeasure` for $0 \le k \le N$, characterized
canonically via the distributional Fourier–Laplace relation: its inverse $b$-line Fourier
transform $g = \mathcal{F}_b^{-1}(\Phi) \in L^2(\mathbb{R})$ has moments
$\xi^k g(\xi) \in L^2(\mathbb{R})$ with $\mathcal{F}_b(\xi^k g) = \partial_s^k \Phi$ for every
$0 \le k \le N$. -/
structure BLineHardySobolev (b : ℝ) (N : ℕ) where
  /-- The underlying vertical-line function $\Phi(b + i \cdot) \in L^2(\mathbb{R}, dy/(2\pi))$. -/
  toLp : Lp ℂ 2 mellinVerticalMeasure
  /-- The $k$-th complex $s$-derivative $(\partial_s^k \Phi)(b + i \cdot) \in L^2(dy/(2\pi))$
  for each $0 \le k \le N$. -/
  derivLp : Fin (N + 1) → Lp ℂ 2 mellinVerticalMeasure
  /-- Compatibility with the distributional $s$-derivative: the inverse $b$-line Fourier
  transform of `derivLp k` equals $\xi \mapsto \xi^k \cdot (\mathcal{F}_b^{-1} \Phi)(\xi)$
  almost everywhere on $\mathbb{R}$. -/
  fourierInv_derivLp : ∀ k : Fin (N + 1),
    (bLineFourierEquiv.symm (derivLp k) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ ((ξ : ℂ) ^ (k : ℕ)) * (bLineFourierEquiv.symm toLp : ℝ → ℂ) ξ

namespace BLineHardySobolev

variable {b : ℝ} {N : ℕ}

/-- The $0$-th derivative component `Φ.derivLp 0` equals `Φ.toLp`. -/
@[simp]
theorem derivLp_zero (Φ : BLineHardySobolev b N) : Φ.derivLp 0 = Φ.toLp := by
  apply bLineFourierEquiv.symm.injective
  apply Lp.ext
  filter_upwards [Φ.fourierInv_derivLp 0] with ξ hξ
  simpa using hξ

/-- Extensionality characterization for `BLineHardySobolev`: equality reduces to `.toLp`. -/
theorem ext_iff {Φ Ψ : BLineHardySobolev b N} : Φ = Ψ ↔ Φ.toLp = Ψ.toLp := by
  constructor
  · intro h; rw [h]
  · intro h
    cases Φ with
    | mk t₁ d₁ h₁ =>
      cases Ψ with
      | mk t₂ d₂ h₂ =>
        dsimp only at h
        subst h
        have hd : d₁ = d₂ := by
          funext k
          apply bLineFourierEquiv.symm.injective
          apply Lp.ext
          filter_upwards [h₁ k, h₂ k] with ξ hξ1 hξ2
          rw [hξ1, hξ2]
        subst hd
        rfl

/-- Extensionality for `BLineHardySobolev` from equality of `.toLp`. -/
@[ext]
theorem ext {Φ Ψ : BLineHardySobolev b N} (h : Φ.toLp = Ψ.toLp) : Φ = Ψ :=
  ext_iff.mpr h

/-- The underlying inverse $b$-line Fourier transform of $\Phi \in \mathrm{HS}_b^{2N,2}(\mathbb{C})$
lies in the weighted space `Lp ℂ 2 (logPolyMeasure N)`. -/
theorem memLp_fourierInv_logPolyMeasure (Φ : BLineHardySobolev b N) :
    MemLp (bLineFourierEquiv.symm Φ.toLp : ℝ → ℂ) 2 (logPolyMeasure N) := by
  have hg_meas_vol : AEStronglyMeasurable (bLineFourierEquiv.symm Φ.toLp : ℝ → ℂ) volume :=
    Lp.aestronglyMeasurable _
  have hmeas_lp : Measurable (fun ξ ↦ ENNReal.ofReal (logPolyWeight N ξ)) :=
    ENNReal.measurable_ofReal.comp (measurable_logPolyWeight N)
  have hac_lp_vol : logPolyMeasure N ≪ volume := by
    rw [logPolyMeasure_def]
    exact withDensity_absolutelyContinuous volume _
  have hg_meas : AEStronglyMeasurable (bLineFourierEquiv.symm Φ.toLp : ℝ → ℂ) (logPolyMeasure N) :=
    hg_meas_vol.mono_ac hac_lp_vol
  refine (memLp_two_iff_integrable_sq_norm hg_meas).mpr ?_
  rw [logPolyMeasure_def, integrable_withDensity_iff_integrable_smul₀' hmeas_lp.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hterm : ∀ k : Fin (N + 1),
      Integrable (fun ξ : ℝ ↦ ξ ^ (2 * (k : ℕ)) * ‖(bLineFourierEquiv.symm Φ.toLp : ℝ → ℂ) ξ‖ ^ 2)
        volume := fun k ↦ by
    have hdk : Integrable (fun ξ : ℝ ↦ ‖(bLineFourierEquiv.symm (Φ.derivLp k) : ℝ → ℂ) ξ‖ ^ 2)
        volume := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
    refine hdk.congr ?_
    filter_upwards [Φ.fourierInv_derivLp k] with ξ hξ
    rw [hξ, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← pow_mul,
      mul_comm (k : ℕ) 2, pow_mul, sq_abs, ← pow_mul]
  have hsum : Integrable
      (fun ξ : ℝ ↦ ∑ k : Fin (N + 1),
        ξ ^ (2 * (k : ℕ)) * ‖(bLineFourierEquiv.symm Φ.toLp : ℝ → ℂ) ξ‖ ^ 2) volume :=
    integrable_finsetSum Finset.univ fun k _ ↦ hterm k
  refine hsum.congr (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (logPolyWeight_nonneg N ξ), logPolyWeight_def,
    Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun k ↦ ξ ^ (2 * k) *
      ‖(bLineFourierEquiv.symm Φ.toLp : ℝ → ℂ) ξ‖ ^ 2) (N + 1)]

/-- Canonical map $\mathrm{HS}_b^{2N,2}(\mathbb{C}) \to L^2(\mathbb{R}, \mu_{\mathrm{log}, N})$
sending $\Phi$ to its inverse $b$-line Fourier transform. -/
def toLogPolyLp (Φ : BLineHardySobolev b N) : Lp ℂ 2 (logPolyMeasure N) :=
  Φ.memLp_fourierInv_logPolyMeasure.toLp (bLineFourierEquiv.symm Φ.toLp : ℝ → ℂ)

/-- Construct an element of $\mathrm{HS}_b^{2N,2}(\mathbb{C})$ from any
$g \in L^2(\mathbb{R}, \mu_{\mathrm{log}, N})$. -/
def ofLogPolyLp (g : Lp ℂ 2 (logPolyMeasure N)) : BLineHardySobolev b N :=
  have hg_meas_vol : AEStronglyMeasurable (g : ℝ → ℂ) volume :=
    (Lp.aestronglyMeasurable g).mono_ac (volume_ac_logPolyMeasure N)
  have hmem_pow : ∀ k : Fin (N + 1),
      MemLp (fun ξ : ℝ ↦ ((ξ : ℂ) ^ (k : ℕ)) * g ξ) 2 volume := fun k ↦ by
    have hL2 : Integrable (fun ξ ↦ ‖(g : ℝ → ℂ) ξ‖ ^ 2) (logPolyMeasure N) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
    have hmeas_lp : Measurable (fun ξ ↦ ENNReal.ofReal (logPolyWeight N ξ)) :=
      ENNReal.measurable_ofReal.comp (measurable_logPolyWeight N)
    have hL2' : Integrable (fun ξ ↦ (ENNReal.ofReal (logPolyWeight N ξ)).toReal •
        ‖(g : ℝ → ℂ) ξ‖ ^ 2) volume := by
      refine (integrable_withDensity_iff_integrable_smul₀' hmeas_lp.aemeasurable
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp ?_
      rw [← logPolyMeasure_def]
      exact hL2
    have hdom : Integrable (fun ξ ↦ logPolyWeight N ξ * ‖(g : ℝ → ℂ) ξ‖ ^ 2) volume :=
      hL2'.congr (ae_of_all _ fun ξ ↦ by
        simp only [smul_eq_mul, ENNReal.toReal_ofReal (logPolyWeight_nonneg N ξ)])
    have hmk : AEStronglyMeasurable (fun ξ : ℝ ↦ ((ξ : ℂ) ^ (k : ℕ)) * g ξ) volume :=
      ((Complex.continuous_ofReal.pow (k : ℕ)).aestronglyMeasurable).mul hg_meas_vol
    refine (memLp_two_iff_integrable_sq_norm hmk).mpr (hdom.mono' (hmk.norm.pow 2)
      (ae_of_all _ fun ξ ↦ ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, ← pow_mul, mul_comm (k : ℕ) 2, pow_mul, sq_abs, ← pow_mul]
    exact mul_le_mul_of_nonneg_right
      (pow_two_mul_le_logPolyWeight (Nat.lt_succ_iff.mp k.2) ξ) (sq_nonneg _)
  have hg_vol : MemLp (g : ℝ → ℂ) 2 volume := by
    simpa using hmem_pow 0
  { toLp := bLineFourierEquiv (hg_vol.toLp g)
    derivLp := fun k ↦ bLineFourierEquiv ((hmem_pow k).toLp _)
    fourierInv_derivLp := fun k ↦ by
      simp only [LinearIsometryEquiv.symm_apply_apply]
      filter_upwards [(hmem_pow k).coeFn_toLp, hg_vol.coeFn_toLp] with ξ h1 h2
      rw [h1, h2] }

/-- Injectivity of `BLineHardySobolev.toLogPolyLp`. -/
theorem toLogPolyLp_injective : Function.Injective (toLogPolyLp (b := b) (N := N)) := by
  intro Φ Ψ h
  apply ext
  apply bLineFourierEquiv.symm.injective
  apply Lp.ext
  have hae : (bLineFourierEquiv.symm Φ.toLp : ℝ → ℂ) =ᵐ[logPolyMeasure N]
      (bLineFourierEquiv.symm Ψ.toLp : ℝ → ℂ) := by
    have h1 := Φ.memLp_fourierInv_logPolyMeasure.coeFn_toLp
    have h2 := Ψ.memLp_fourierInv_logPolyMeasure.coeFn_toLp
    have heq : (Φ.toLogPolyLp : ℝ → ℂ) =ᵐ[logPolyMeasure N] (Ψ.toLogPolyLp : ℝ → ℂ) := by
      rw [h]
    exact h1.symm.trans (heq.trans h2)
  exact (volume_ac_logPolyMeasure N).ae_eq hae

/-- Left inverse relation `ofLogPolyLp Φ.toLogPolyLp = Φ`. -/
@[simp]
theorem ofLogPolyLp_toLogPolyLp (Φ : BLineHardySobolev b N) :
    ofLogPolyLp Φ.toLogPolyLp = Φ := by
  apply ext
  dsimp only [ofLogPolyLp]
  apply bLineFourierEquiv.symm.injective
  simp only [LinearIsometryEquiv.symm_apply_apply]
  apply Lp.ext
  have h1 := (volume_ac_logPolyMeasure N).ae_eq Φ.memLp_fourierInv_logPolyMeasure.coeFn_toLp
  filter_upwards [MemLp.coeFn_toLp (f := (Φ.toLogPolyLp : ℝ → ℂ)) _, h1] with ξ hξ1 hξ2
  exact hξ1.trans hξ2

/-- Right inverse relation `(ofLogPolyLp g).toLogPolyLp = g`. -/
@[simp]
theorem toLogPolyLp_ofLogPolyLp (g : Lp ℂ 2 (logPolyMeasure N)) :
    (ofLogPolyLp (b := b) g).toLogPolyLp = g := by
  apply Lp.ext
  have h1 := (ofLogPolyLp (b := b) g).memLp_fourierInv_logPolyMeasure.coeFn_toLp
  have h2 : (bLineFourierEquiv.symm (ofLogPolyLp (b := b) g).toLp : ℝ → ℂ) =ᵐ[volume] g := by
    dsimp only [ofLogPolyLp]
    simp only [LinearIsometryEquiv.symm_apply_apply]
    exact MemLp.coeFn_toLp (f := (g : ℝ → ℂ)) _
  have hac_lp_vol : logPolyMeasure N ≪ volume := by
    rw [logPolyMeasure_def]
    exact withDensity_absolutelyContinuous volume _
  exact h1.trans (hac_lp_vol.ae_eq h2)

/-- Underlying bijection `BLineHardySobolev b N ≃ Lp ℂ 2 (logPolyMeasure N)` used to transport
the Hilbert space structure cleanly without instance diamonds. -/
def toLogPolyEquivFun (b : ℝ) (N : ℕ) :
    BLineHardySobolev b N ≃ Lp ℂ 2 (logPolyMeasure N) where
  toFun := toLogPolyLp
  invFun := ofLogPolyLp
  left_inv := ofLogPolyLp_toLogPolyLp
  right_inv := toLogPolyLp_ofLogPolyLp

/-- Zero element of `BLineHardySobolev b N`. -/
instance instZeroBLineHardySobolev : Zero (BLineHardySobolev b N) where
  zero :=
    { toLp := 0
      derivLp := fun _ ↦ 0
      fourierInv_derivLp := fun _ ↦ by
        filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ _
        simp }

/-- Addition on `BLineHardySobolev b N`. -/
instance instAddBLineHardySobolev : Add (BLineHardySobolev b N) where
  add Φ Ψ :=
    { toLp := Φ.toLp + Ψ.toLp
      derivLp := fun k ↦ Φ.derivLp k + Ψ.derivLp k
      fourierInv_derivLp := fun k ↦ by
        rw [map_add, map_add]
        filter_upwards [Lp.coeFn_add (bLineFourierEquiv.symm (Φ.derivLp k))
            (bLineFourierEquiv.symm (Ψ.derivLp k)),
          Lp.coeFn_add (bLineFourierEquiv.symm Φ.toLp) (bLineFourierEquiv.symm Ψ.toLp),
          Φ.fourierInv_derivLp k, Ψ.fourierInv_derivLp k] with ξ h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, mul_add] }

/-- Subtraction on `BLineHardySobolev b N`. -/
instance instSubBLineHardySobolev : Sub (BLineHardySobolev b N) where
  sub Φ Ψ :=
    { toLp := Φ.toLp - Ψ.toLp
      derivLp := fun k ↦ Φ.derivLp k - Ψ.derivLp k
      fourierInv_derivLp := fun k ↦ by
        rw [map_sub, map_sub]
        filter_upwards [Lp.coeFn_sub (bLineFourierEquiv.symm (Φ.derivLp k))
            (bLineFourierEquiv.symm (Ψ.derivLp k)),
          Lp.coeFn_sub (bLineFourierEquiv.symm Φ.toLp) (bLineFourierEquiv.symm Ψ.toLp),
          Φ.fourierInv_derivLp k, Ψ.fourierInv_derivLp k] with ξ h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4, mul_sub] }

/-- Negation on `BLineHardySobolev b N`. -/
instance instNegBLineHardySobolev : Neg (BLineHardySobolev b N) where
  neg Φ :=
    { toLp := -Φ.toLp
      derivLp := fun k ↦ -Φ.derivLp k
      fourierInv_derivLp := fun k ↦ by
        rw [map_neg, map_neg]
        filter_upwards [Lp.coeFn_neg (bLineFourierEquiv.symm (Φ.derivLp k)),
          Lp.coeFn_neg (bLineFourierEquiv.symm Φ.toLp),
          Φ.fourierInv_derivLp k] with ξ h1 h2 h3
        rw [h1, Pi.neg_apply, h2, Pi.neg_apply, h3, mul_neg] }

/-- Scalar multiplication on `BLineHardySobolev b N`. -/
instance instSMulBLineHardySobolev {R : Type*} [SMul R ℂ]
    [SMul R (Lp ℂ 2 mellinVerticalMeasure)] [IsScalarTower R ℂ (Lp ℂ 2 mellinVerticalMeasure)] :
    SMul R (BLineHardySobolev b N) where
  smul c Φ :=
    { toLp := c • Φ.toLp
      derivLp := fun k ↦ c • Φ.derivLp k
      fourierInv_derivLp := fun k ↦ by
        rw [← smul_one_smul ℂ c (Φ.derivLp k), ← smul_one_smul ℂ c Φ.toLp, map_smul, map_smul]
        filter_upwards [Lp.coeFn_smul (c • (1 : ℂ)) (bLineFourierEquiv.symm (Φ.derivLp k)),
          Lp.coeFn_smul (c • (1 : ℂ)) (bLineFourierEquiv.symm Φ.toLp),
          Φ.fourierInv_derivLp k] with ξ h1 h2 h3
        rw [h1, Pi.smul_apply, h2, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h3]
        ring }

@[simp] theorem toLp_zero : (0 : BLineHardySobolev b N).toLp = 0 := rfl

@[simp] theorem toLp_add (Φ Ψ : BLineHardySobolev b N) : (Φ + Ψ).toLp = Φ.toLp + Ψ.toLp := rfl

@[simp] theorem toLp_sub (Φ Ψ : BLineHardySobolev b N) : (Φ - Ψ).toLp = Φ.toLp - Ψ.toLp := rfl

@[simp] theorem toLp_neg (Φ : BLineHardySobolev b N) : (-Φ).toLp = -Φ.toLp := rfl

@[simp] theorem toLp_smul (c : ℂ) (Φ : BLineHardySobolev b N) : (c • Φ).toLp = c • Φ.toLp := rfl

@[simp] theorem derivLp_add (Φ Ψ : BLineHardySobolev b N) (k : Fin (N + 1)) :
    (Φ + Ψ).derivLp k = Φ.derivLp k + Ψ.derivLp k := rfl

@[simp] theorem derivLp_sub (Φ Ψ : BLineHardySobolev b N) (k : Fin (N + 1)) :
    (Φ - Ψ).derivLp k = Φ.derivLp k - Ψ.derivLp k := rfl

@[simp] theorem derivLp_neg (Φ : BLineHardySobolev b N) (k : Fin (N + 1)) :
    (-Φ).derivLp k = -Φ.derivLp k := rfl

@[simp] theorem derivLp_smul (c : ℂ) (Φ : BLineHardySobolev b N) (k : Fin (N + 1)) :
    (c • Φ).derivLp k = c • Φ.derivLp k := rfl

/-- Injectivity of the projection `BLineHardySobolev.toLp`. -/
theorem toLp_injective : Function.Injective (toLp (b := b) (N := N)) :=
  fun _ _ h ↦ ext h

/-- Additive commutative group structure on `BLineHardySobolev b N`. -/
instance instAddCommGroupBLineHardySobolev : AddCommGroup (BLineHardySobolev b N) :=
  fast_instance% toLp_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Coercion `BLineHardySobolev b N →+ Lp ℂ 2 mellinVerticalMeasure`. -/
def toLpAddMonoidHom (b : ℝ) (N : ℕ) :
    BLineHardySobolev b N →+ Lp ℂ 2 mellinVerticalMeasure where
  toFun := toLp
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Complex vector space structure on `BLineHardySobolev b N`. -/
instance instModuleComplexBLineHardySobolev : Module ℂ (BLineHardySobolev b N) :=
  fast_instance% toLp_injective.module ℂ (toLpAddMonoidHom b N) fun _ _ ↦ rfl

/-- Additivity of `BLineHardySobolev.toLogPolyLp`. -/
theorem toLogPolyLp_add (Φ Ψ : BLineHardySobolev b N) :
    (Φ + Ψ).toLogPolyLp = Φ.toLogPolyLp + Ψ.toLogPolyLp := by
  have hac : logPolyMeasure N ≪ volume := by
    rw [logPolyMeasure_def]; exact withDensity_absolutelyContinuous volume _
  have hadd_f : (bLineFourierEquiv.symm (Φ + Ψ).toLp : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ (bLineFourierEquiv.symm Φ.toLp : ℝ → ℂ) ξ +
        (bLineFourierEquiv.symm Ψ.toLp : ℝ → ℂ) ξ := by
    rw [toLp_add, map_add]
    exact Lp.coeFn_add (bLineFourierEquiv.symm Φ.toLp) (bLineFourierEquiv.symm Ψ.toLp)
  apply Lp.ext
  filter_upwards [(Φ + Ψ).memLp_fourierInv_logPolyMeasure.coeFn_toLp,
    Lp.coeFn_add Φ.toLogPolyLp Ψ.toLogPolyLp,
    Φ.memLp_fourierInv_logPolyMeasure.coeFn_toLp,
    Ψ.memLp_fourierInv_logPolyMeasure.coeFn_toLp,
    hac.ae_eq hadd_f] with ξ h1 h2 h3 h4 h5
  change ((Φ + Ψ).memLp_fourierInv_logPolyMeasure.toLp _ : ℝ → ℂ) ξ = _
  rw [h1, h2, Pi.add_apply]
  change _ = (Φ.memLp_fourierInv_logPolyMeasure.toLp _ : ℝ → ℂ) ξ +
    (Ψ.memLp_fourierInv_logPolyMeasure.toLp _ : ℝ → ℂ) ξ
  rw [h3, h4, h5]

/-- Homogeneity of `BLineHardySobolev.toLogPolyLp`. -/
theorem toLogPolyLp_smul (c : ℂ) (Φ : BLineHardySobolev b N) :
    (c • Φ).toLogPolyLp = c • Φ.toLogPolyLp := by
  have hac : logPolyMeasure N ≪ volume := by
    rw [logPolyMeasure_def]; exact withDensity_absolutelyContinuous volume _
  have hsmul_f : (bLineFourierEquiv.symm (c • Φ).toLp : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ c • (bLineFourierEquiv.symm Φ.toLp : ℝ → ℂ) ξ := by
    rw [toLp_smul, map_smul]
    exact Lp.coeFn_smul c (bLineFourierEquiv.symm Φ.toLp)
  apply Lp.ext
  filter_upwards [(c • Φ).memLp_fourierInv_logPolyMeasure.coeFn_toLp,
    Lp.coeFn_smul c Φ.toLogPolyLp,
    Φ.memLp_fourierInv_logPolyMeasure.coeFn_toLp,
    hac.ae_eq hsmul_f] with ξ h1 h2 h3 h4
  change ((c • Φ).memLp_fourierInv_logPolyMeasure.toLp _ : ℝ → ℂ) ξ = _
  rw [h1, h2, Pi.smul_apply]
  change _ = c • (Φ.memLp_fourierInv_logPolyMeasure.toLp _ : ℝ → ℂ) ξ
  rw [h3, h4]

/-- Linear map `BLineHardySobolev b N →ₗ[ℂ] Lp ℂ 2 (logPolyMeasure N)`. -/
def toLogPolyLinearMap (b : ℝ) (N : ℕ) :
    BLineHardySobolev b N →ₗ[ℂ] Lp ℂ 2 (logPolyMeasure N) where
  toFun := toLogPolyLp
  map_add' := toLogPolyLp_add
  map_smul' := toLogPolyLp_smul

/-- Normed additive commutative group structure on `BLineHardySobolev b N` induced by
`toLogPolyLinearMap b N`. -/
instance instNormedAddCommGroupBLineHardySobolev : NormedAddCommGroup (BLineHardySobolev b N) :=
  fast_instance% NormedAddCommGroup.induced (BLineHardySobolev b N) (Lp ℂ 2 (logPolyMeasure N))
    (toLogPolyLinearMap b N) toLogPolyLp_injective

/-- Norm preservation of `BLineHardySobolev.toLogPolyLp`. -/
@[simp]
theorem norm_toLogPolyLp_eq (Φ : BLineHardySobolev b N) : ‖Φ.toLogPolyLp‖ = ‖Φ‖ := rfl

/-- Normed complex vector space structure on `BLineHardySobolev b N`. -/
instance instNormedSpaceComplexBLineHardySobolev : NormedSpace ℂ (BLineHardySobolev b N) where
  norm_smul_le c Φ := by
    rw [← norm_toLogPolyLp_eq, ← norm_toLogPolyLp_eq, toLogPolyLp_smul, norm_smul]

/-- Hilbert inner product space structure on `BLineHardySobolev b N`. -/
instance instInnerProductSpaceComplexBLineHardySobolev :
    InnerProductSpace ℂ (BLineHardySobolev b N) where
  inner Φ Ψ := inner ℂ Φ.toLogPolyLp Ψ.toLogPolyLp
  norm_sq_eq_re_inner Φ := norm_sq_eq_re_inner Φ.toLogPolyLp
  conj_inner_symm Φ Ψ := inner_conj_symm Φ.toLogPolyLp Ψ.toLogPolyLp
  add_left Φ₁ Φ₂ Ψ := by simp [toLogPolyLp_add, inner_add_left]
  smul_left Φ Ψ c := by simp [toLogPolyLp_smul, inner_smul_left]

/-- Unitary equivalence `BLineHardySobolev b N ≃ₗᵢ[ℂ] Lp ℂ 2 (logPolyMeasure N)`. -/
def toLogPolyEquiv (b : ℝ) (N : ℕ) :
    BLineHardySobolev b N ≃ₗᵢ[ℂ] Lp ℂ 2 (logPolyMeasure N) where
  __ := toLogPolyLinearMap b N
  invFun := ofLogPolyLp
  left_inv := ofLogPolyLp_toLogPolyLp
  right_inv := toLogPolyLp_ofLogPolyLp
  norm_map' _ := rfl

/-- Evaluation formula `toLogPolyEquiv b N Φ = Φ.toLogPolyLp`. -/
@[simp]
theorem toLogPolyEquiv_apply (Φ : BLineHardySobolev b N) :
    toLogPolyEquiv b N Φ = Φ.toLogPolyLp := rfl

/-- Completeness of `BLineHardySobolev b N`. -/
instance instCompleteSpaceBLineHardySobolev : CompleteSpace (BLineHardySobolev b N) :=
  (toLogPolyEquiv b N).toIsometryEquiv.completeSpace

/-- **Norm formula for $\mathrm{HS}_b^{2N,2}(\mathbb{C})$**: the squared Hilbert norm equals the
sum of squared $L^2(dy/(2\pi))$-norms of the derivatives $\partial_s^k \Phi$ for $0 \le k \le N$. -/
theorem norm_sq_eq_sum (Φ : BLineHardySobolev b N) :
    ‖Φ‖ ^ 2 = ∑ k : Fin (N + 1), ‖Φ.derivLp k‖ ^ 2 := by
  rw [← norm_toLogPolyLp_eq Φ, norm_sq_logPolyMeasure_eq_sum Φ.toLogPolyLp,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ ∫ ξ : ℝ, ‖(Φ.toLogPolyLp : ℝ → ℂ) ξ * ((ξ : ℂ) ^ k)‖ ^ 2)
      (N + 1)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hnorm_k : ‖Φ.derivLp k‖ ^ 2 =
      ∫ ξ : ℝ, ‖(bLineFourierEquiv.symm (Φ.derivLp k) : ℝ → ℂ) ξ‖ ^ 2 := by
    rw [← bLineFourierEquiv.symm.norm_map (Φ.derivLp k), Lp.integral_norm_sq_eq_norm_sq]
  rw [hnorm_k]
  refine integral_congr_ae ?_
  have hcoe := (volume_ac_logPolyMeasure N).ae_eq Φ.memLp_fourierInv_logPolyMeasure.coeFn_toLp
  filter_upwards [hcoe, Φ.fourierInv_derivLp k] with ξ hξ1 hξ2
  change ‖(Φ.memLp_fourierInv_logPolyMeasure.toLp _ : ℝ → ℂ) ξ * ((ξ : ℂ) ^ (k : ℕ))‖ ^ 2 = _
  rw [hξ1, hξ2, mul_comm]

/-- Each $k$-th derivative norm equals the integral
$\frac{1}{2\pi} \int_{-\infty}^\infty |(\partial_s^k \Phi)(b + iy)|^2 \, dy$. -/
theorem norm_derivLp_sq_eq_integral (Φ : BLineHardySobolev b N) (k : Fin (N + 1)) :
    ‖Φ.derivLp k‖ ^ 2 = (2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖(Φ.derivLp k : ℝ → ℂ) y‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (Φ.derivLp k)]
  have hsmul := integral_smul_measure (μ := (volume : Measure ℝ))
    (fun y : ℝ ↦ ‖(Φ.derivLp k : ℝ → ℂ) y‖ ^ 2) (ENNReal.ofReal (2 * Real.pi)⁻¹)
  rwa [← mellinVerticalMeasure_def, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hsmul

/-- The $k$-th derivative projection $\partial_s^k : \mathrm{HS}_b^{2N,2}(\mathbb{C}) \to
L^2(\mathbb{R}, dy/(2\pi))$ is a continuous linear map of norm $\le 1$. -/
def derivCLM (b : ℝ) (N : ℕ) (k : Fin (N + 1)) :
    BLineHardySobolev b N →L[ℂ] Lp ℂ 2 mellinVerticalMeasure :=
  LinearMap.mkContinuous
    { toFun := fun Φ : BLineHardySobolev b N ↦ Φ.derivLp k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun Φ ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖Φ.derivLp k‖ ^ 2 ≤ ‖Φ‖ ^ 2 := by
        rw [norm_sq_eq_sum Φ]
        exact Finset.single_le_sum (f := fun j : Fin (N + 1) ↦ ‖Φ.derivLp j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
      exact le_of_sq_le_sq hsq (norm_nonneg Φ)

end BLineHardySobolev

end BLineHardySobolevDef

/-! ### The $b$-line Mellin linear isometric isomorphism -/

section BLineMellinIsometry

/-- The Mellin transform extends by continuity to a linear isometric isomorphism
$$\mathcal{M}_{b, N} : W_b^{2N, 2}(\mathbb{R}_{>0}) \xrightarrow{\;\sim\;}
  \mathrm{HS}_b^{2N, 2}(\mathbb{C}).$$ -/
def bLineMellinEquiv (b : ℝ) (N : ℕ) :
    BLineSobolevSpace b N ≃ₗᵢ[ℂ] BLineHardySobolev b N :=
  (bLineSobolevLogEquiv b N).trans (BLineHardySobolev.toLogPolyEquiv b N).symm

/-- Logarithmic-representation compatibility `(bLineMellinEquiv b N f).toLogPolyLp =
bLineSobolevLogEquiv b N f`. -/
theorem toLogPolyLp_bLineMellinEquiv (b : ℝ) (N : ℕ) (f : BLineSobolevSpace b N) :
    (bLineMellinEquiv b N f).toLogPolyLp = bLineSobolevLogEquiv b N f := by
  rw [bLineMellinEquiv, LinearIsometryEquiv.trans_apply, ← BLineHardySobolev.toLogPolyEquiv_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- Exact seminorm-by-seminorm Plancherel identity for `bLineMellinEquiv`:
for every $f \in W_b^{2N, 2}(\mathbb{R}_{>0})$ and $0 \le k \le N$,
$$\|\partial_s^k (\mathcal{M}_{b, N} f)\|_{L^2(dy/(2\pi))}^2 = \|f\|_{b, k}^2.$$ -/
theorem norm_derivLp_bLineMellinEquiv_sq {b : ℝ} {N : ℕ} (f : BLineSobolevSpace b N)
    (k : Fin (N + 1)) :
    ‖(bLineMellinEquiv b N f).derivLp k‖ ^ 2 = bLineSobolevSeminormSq b k f := by
  let g : Lp ℂ 2 (logPolyMeasure N) := bLineSobolevLogEquiv b N f
  have h1 : ‖(bLineMellinEquiv b N f).derivLp k‖ ^ 2 =
      ∫ ξ : ℝ, ‖((ξ : ℂ) ^ (k : ℕ)) * g ξ‖ ^ 2 := by
    rw [← bLineFourierEquiv.symm.norm_map ((bLineMellinEquiv b N f).derivLp k),
      ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    have hinv := (bLineMellinEquiv b N f).fourierInv_derivLp k
    have hto : (bLineFourierEquiv.symm (bLineMellinEquiv b N f).toLp : ℝ → ℂ) =ᵐ[volume] g := by
      have hcoe : ((bLineMellinEquiv b N f).toLogPolyLp : ℝ → ℂ) =ᵐ[volume]
          (bLineFourierEquiv.symm (bLineMellinEquiv b N f).toLp : ℝ → ℂ) :=
        (volume_ac_logPolyMeasure N).ae_eq
          (bLineMellinEquiv b N f).memLp_fourierInv_logPolyMeasure.coeFn_toLp
      rw [toLogPolyLp_bLineMellinEquiv] at hcoe
      exact hcoe.symm
    filter_upwards [hinv, hto] with ξ hξ1 hξ2
    rw [hξ1, hξ2]
  rw [h1, bLineSobolevSeminormSq_def, ← measurePreserving_exp_mellinMeasure_zero.integral_comp
    measurableEmbedding_exp]
  refine integral_congr_ae ?_
  have hlog := (volume_ac_logPolyMeasure N).ae_eq (coeFn_bLineSobolevLogEquiv b N f)
  filter_upwards [hlog] with ξ hξ
  rw [hξ, Real.log_exp, Real.rpow_def_of_pos (Real.exp_pos ξ), Real.log_exp,
    norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_pow, mul_pow, ← Real.exp_nat_mul, norm_mul, mul_pow]
  have hexp : Real.exp ((2 : ℕ) * (b * ξ)) = Real.exp (ξ * (2 * b)) := by
    congr 1; push_cast; ring
  rw [hexp]
  ring

/-- For any $\phi \in \mathcal{S}_E(\mathbb{R}_{>0})$, $b \in \mathbb{R}$, and $k \in \mathbb{N}$,
the weighted logarithmic function $\xi \mapsto \xi^k e^{b \xi} \phi(e^\xi)$ is integrable on
$\mathbb{R}$. -/
theorem HasExponentialDecayPosReal.integrable_pow_mul_logTransform {φ : ℝ → ℂ}
    (hφ : HasExponentialDecayPosReal φ) (b : ℝ) (k : ℕ) :
    Integrable (fun ξ : ℝ ↦ ((ξ : ℂ) ^ k) * logTransformFun b φ ξ) volume := by
  have hcont : Continuous (fun ξ : ℝ ↦ ((ξ : ℂ) ^ k) * logTransformFun b φ ξ) := by
    have hfun : (fun ξ : ℝ ↦ ((ξ : ℂ) ^ k) * logTransformFun b φ ξ) =
        fun ξ : ℝ ↦ ((ξ : ℂ) ^ k) * (((Real.exp (b * ξ) : ℝ) : ℂ) * φ (Real.exp ξ)) :=
      funext fun ξ ↦ by rw [logTransformFun_def]
    rw [hfun]
    exact (Complex.continuous_ofReal.pow k).mul
      ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).mul hφ.2.1.continuous)
  let c : ℝ := |b| + (k : ℝ) + 1
  obtain ⟨C, hC⟩ := hφ.2.2 c 0
  have hC0 : 0 ≤ C := by
    have h0 := hC 0
    simp only [abs_zero, mul_zero, Real.exp_zero, one_mul, iteratedDeriv_zero] at h0
    exact (norm_nonneg _).trans h0
  have hdom : Integrable (fun ξ : ℝ ↦ (C * (k.factorial : ℝ)) * Real.exp (-|ξ|)) volume := by
    have h1 : Integrable (fun ξ : ℝ ↦ Real.exp (-|ξ|)) volume := by
      have hpos : IntegrableOn (fun ξ : ℝ ↦ Real.exp (-ξ)) (Ici (0 : ℝ)) volume := by
        rw [integrableOn_Ici_iff_integrableOn_Ioi]
        simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
      have hneg : IntegrableOn (fun ξ : ℝ ↦ Real.exp ξ) (Iic (0 : ℝ)) volume := by
        simpa using integrableOn_exp_mul_Iic (a := 1) (by norm_num) 0
      rw [← integrableOn_univ, ← Iic_union_Ici (a := (0 : ℝ)), integrableOn_union]
      exact ⟨hneg.congr_fun (fun ξ hξ ↦ by simp [abs_of_nonpos hξ]) measurableSet_Iic,
        hpos.congr_fun (fun ξ hξ ↦ by simp [abs_of_nonneg hξ]) measurableSet_Ici⟩
    exact h1.const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
  have hpow : |ξ| ^ k ≤ (k.factorial : ℝ) * Real.exp |ξ| := by
    have hsum := Real.pow_div_factorial_le_exp |ξ| (abs_nonneg ξ) k
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    exact (div_le_iff₀ hfac).mp hsum |> fun h ↦ by linarith
  have hpow' : |ξ| ^ k ≤ (k.factorial : ℝ) * Real.exp ((k : ℝ) * |ξ|) := by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      exact hpow.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (le_mul_of_one_le_left (abs_nonneg ξ) hk1)) (by positivity))
  have hφ_bd : ‖φ (Real.exp ξ)‖ ≤ C * Real.exp (-c * |ξ|) := by
    have h0 := hC ξ; rw [iteratedDeriv_zero] at h0
    calc
      ‖φ (Real.exp ξ)‖ = Real.exp (-c * |ξ|) * (Real.exp (c * |ξ|) * ‖φ (Real.exp ξ)‖) := by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ ≤ Real.exp (-c * |ξ|) * C := mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le
      _ = C * Real.exp (-c * |ξ|) := mul_comm _ _
  have hb : Real.exp (b * ξ) ≤ Real.exp (|b| * |ξ|) :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans_eq (abs_mul b ξ))
  rw [logTransformFun_def, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    |ξ| ^ k * (Real.exp (b * ξ) * ‖φ (Real.exp ξ)‖)
        ≤ ((k.factorial : ℝ) * Real.exp ((k : ℝ) * |ξ|)) *
          (Real.exp (|b| * |ξ|) * (C * Real.exp (-c * |ξ|))) :=
        mul_le_mul hpow' (mul_le_mul hb hφ_bd (norm_nonneg _) (Real.exp_pos _).le)
          (by positivity) (by positivity)
    _ = (C * (k.factorial : ℝ)) * Real.exp (((k : ℝ) + |b| - c) * |ξ|) := by
        have h1 : Real.exp ((k : ℝ) * |ξ|) * (Real.exp (|b| * |ξ|) * Real.exp (-c * |ξ|)) =
            Real.exp (((k : ℝ) + |b| - c) * |ξ|) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc
          ((k.factorial : ℝ) * Real.exp ((k : ℝ) * |ξ|)) *
              (Real.exp (|b| * |ξ|) * (C * Real.exp (-c * |ξ|)))
              = (C * (k.factorial : ℝ)) *
                (Real.exp ((k : ℝ) * |ξ|) * (Real.exp (|b| * |ξ|) * Real.exp (-c * |ξ|))) := by
                ring
          _ = (C * (k.factorial : ℝ)) * Real.exp (((k : ℝ) + |b| - c) * |ξ|) := by rw [h1]
    _ = (C * (k.factorial : ℝ)) * Real.exp (-|ξ|) := by
        congr 2; dsimp [c]; ring

/-- On $\mathcal{S}_E(\mathbb{R}_{>0})$, the classical Mellin transform
`mellin φ s = ∫ t in Ioi 0, (t : ℂ) ^ (s - 1) * φ t` agrees with the $b$-line Fourier integral
$\int_{\mathbb{R}} e^{b \xi} \phi(e^\xi) e^{i y \xi} \, d\xi$ at $s = b + i y$. -/
theorem mellin_eq_integral_logTransform (φ : ℝ → ℂ) (b y : ℝ) :
    mellin φ ((b : ℂ) + (y : ℂ) * Complex.I) =
      ∫ ξ : ℝ, logTransformFun b φ ξ * Complex.exp (Complex.I * (y : ℂ) * (ξ : ℂ)) := by
  have himg : Real.exp '' Set.univ = Ioi (0 : ℝ) := by
    rw [Set.image_univ, Real.range_exp]
  rw [mellin, ← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun ξ _ ↦ (Real.hasDerivAt_exp ξ).hasDerivWithinAt) Real.exp_injective.injOn,
    Measure.restrict_univ]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [abs_of_pos (Real.exp_pos ξ), Complex.real_smul, smul_eq_mul, logTransformFun_def]
  have hcpow : ((Real.exp ξ : ℝ) : ℂ) ^ (((b : ℂ) + (y : ℂ) * Complex.I) - 1) =
      Complex.exp (((b : ℂ) + (y : ℂ) * Complex.I - 1) * (ξ : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos ξ).ne'),
      ← Complex.ofReal_log (Real.exp_pos ξ).le, Real.log_exp, mul_comm]
  rw [hcpow, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  have h2 : ((Real.exp (b * ξ) : ℝ) : ℂ) * φ (Real.exp ξ) *
      Complex.exp (Complex.I * (y : ℂ) * (ξ : ℂ)) =
      (Complex.exp ((b : ℂ) * (ξ : ℂ)) * Complex.exp (Complex.I * (y : ℂ) * (ξ : ℂ))) *
        φ (Real.exp ξ) := by
    rw [Complex.ofReal_exp]; push_cast; ring
  rw [h2, ← Complex.exp_add]
  congr 2
  ring

/-- **Compatibility with the classical Mellin transform**: for every
$\phi \in \mathcal{S}_E(\mathbb{R}_{>0})$, the image of $\phi$ under `bLineMellinEquiv b N`
represents the classical Mellin transform $y \mapsto \mathcal{M}(\phi)(b + i y)$ almost
everywhere on the $b$-line. -/
theorem coeFn_bLineMellinEquiv_expSchwartz {b : ℝ} {N : ℕ} (φ : expSchwartzSubmodule) :
    ((bLineMellinEquiv b N (expSchwartzToBLineSobolev b N φ)).toLp : ℝ → ℂ)
      =ᵐ[mellinVerticalMeasure]
      fun y : ℝ ↦ mellin φ.1 ((b : ℂ) + (y : ℂ) * Complex.I) := by
  have hφ : HasExponentialDecayPosReal φ.1 := mem_expSchwartzSubmodule.mp φ.2
  have hg1 : Integrable (logTransformFun b φ.1) volume := by
    simpa using HasExponentialDecayPosReal.integrable_pow_mul_logTransform hφ b 0
  have hg2_lp : MemLp (logTransformFun b φ.1) 2 (logPolyMeasure N) :=
    hφ.memLp_logPolyMeasure b N
  have hg2 : MemLp (logTransformFun b φ.1) 2 volume := by
    have hle : (volume : Measure ℝ) ≤ logPolyMeasure N := by
      intro s
      rw [logPolyMeasure_def, withDensity_apply' _ s]
      calc
        volume s = ∫⁻ _ in s, 1 ∂volume := (setLIntegral_one s).symm
        _ ≤ ∫⁻ ξ in s, ENNReal.ofReal (logPolyWeight N ξ) ∂volume := by
          refine lintegral_mono fun ξ ↦ ?_
          simpa using ENNReal.ofReal_le_ofReal (one_le_logPolyWeight N ξ)
    exact hg2_lp.mono_measure hle
  have hlog_eq : bLineSobolevLogEquiv b N (expSchwartzToBLineSobolev b N φ) =
      hg2_lp.toLp (logTransformFun b φ.1) := by
    apply Lp.ext
    filter_upwards [coeFn_bLineSobolevLogEquiv b N (expSchwartzToBLineSobolev b N φ),
      ae_comp_exp_of_ae_bLineSobolev (coeFn_expSchwartzToBLineSobolev b N φ),
      hg2_lp.coeFn_toLp] with ξ h1 h2 h3
    rw [h1, h2, h3, logTransformFun_def]
  have htoLp_eq : (bLineMellinEquiv b N (expSchwartzToBLineSobolev b N φ)).toLp =
      bLineFourierEquiv (hg2.toLp (logTransformFun b φ.1)) := by
    apply bLineFourierEquiv.symm.injective
    simp only [LinearIsometryEquiv.symm_apply_apply]
    apply Lp.ext
    have hcoe : ((bLineMellinEquiv b N (expSchwartzToBLineSobolev b N φ)).toLogPolyLp : ℝ → ℂ)
        =ᵐ[volume] (bLineFourierEquiv.symm
          (bLineMellinEquiv b N (expSchwartzToBLineSobolev b N φ)).toLp : ℝ → ℂ) :=
      (volume_ac_logPolyMeasure N).ae_eq
        (bLineMellinEquiv b N
          (expSchwartzToBLineSobolev b N φ)).memLp_fourierInv_logPolyMeasure.coeFn_toLp
    rw [toLogPolyLp_bLineMellinEquiv, hlog_eq] at hcoe
    filter_upwards [hcoe, (volume_ac_logPolyMeasure N).ae_eq hg2_lp.coeFn_toLp,
      hg2.coeFn_toLp] with ξ h1 h2 h3
    rw [← h1, h2, h3]
  rw [htoLp_eq]
  filter_upwards [coeFn_bLineFourierEquiv_of_integrable hg1 hg2] with y hy
  rw [hy, mellin_eq_integral_logTransform]

/-- The $k$-th derivative component of `bLineMellinEquiv b N` applied to
$\phi \in \mathcal{S}_E(\mathbb{R}_{>0})$ equals the Mellin transform of $(\log t)^k \phi(t)$
on the $b$-line (i.e. $\partial_s^k \mathcal{M}(\phi)(b + iy)$). -/
theorem coeFn_derivLp_bLineMellinEquiv_expSchwartz {b : ℝ} {N : ℕ} (φ : expSchwartzSubmodule)
    (k : Fin (N + 1)) :
    ((bLineMellinEquiv b N (expSchwartzToBLineSobolev b N φ)).derivLp k : ℝ → ℂ)
      =ᵐ[mellinVerticalMeasure]
      fun y : ℝ ↦ mellin (fun t ↦ ((Real.log t : ℂ) ^ (k : ℕ)) * φ.1 t)
        ((b : ℂ) + (y : ℂ) * Complex.I) := by
  have hφ : HasExponentialDecayPosReal φ.1 := mem_expSchwartzSubmodule.mp φ.2
  have hg1 : Integrable (fun ξ : ℝ ↦ ((ξ : ℂ) ^ (k : ℕ)) * logTransformFun b φ.1 ξ) volume :=
    HasExponentialDecayPosReal.integrable_pow_mul_logTransform hφ b k
  have hg2_lp : MemLp (logTransformFun b φ.1) 2 (logPolyMeasure N) :=
    hφ.memLp_logPolyMeasure b N
  have hlog_eq : bLineSobolevLogEquiv b N (expSchwartzToBLineSobolev b N φ) =
      hg2_lp.toLp (logTransformFun b φ.1) := by
    apply Lp.ext
    filter_upwards [coeFn_bLineSobolevLogEquiv b N (expSchwartzToBLineSobolev b N φ),
      ae_comp_exp_of_ae_bLineSobolev (coeFn_expSchwartzToBLineSobolev b N φ),
      hg2_lp.coeFn_toLp] with ξ h1 h2 h3
    rw [h1, h2, h3, logTransformFun_def]
  have hto : (bLineFourierEquiv.symm
      (bLineMellinEquiv b N (expSchwartzToBLineSobolev b N φ)).toLp : ℝ → ℂ) =ᵐ[volume]
      logTransformFun b φ.1 := by
    have hcoe : ((bLineMellinEquiv b N (expSchwartzToBLineSobolev b N φ)).toLogPolyLp : ℝ → ℂ)
        =ᵐ[volume] (bLineFourierEquiv.symm
          (bLineMellinEquiv b N (expSchwartzToBLineSobolev b N φ)).toLp : ℝ → ℂ) :=
      (volume_ac_logPolyMeasure N).ae_eq
        (bLineMellinEquiv b N
          (expSchwartzToBLineSobolev b N φ)).memLp_fourierInv_logPolyMeasure.coeFn_toLp
    rw [toLogPolyLp_bLineMellinEquiv, hlog_eq] at hcoe
    exact hcoe.symm.trans ((volume_ac_logPolyMeasure N).ae_eq hg2_lp.coeFn_toLp)
  have hg2k : MemLp (fun ξ : ℝ ↦ ((ξ : ℂ) ^ (k : ℕ)) * logTransformFun b φ.1 ξ) 2 volume := by
    have hdk := Lp.memLp (bLineFourierEquiv.symm
      ((bLineMellinEquiv b N (expSchwartzToBLineSobolev b N φ)).derivLp k))
    refine hdk.ae_eq ?_
    filter_upwards [(bLineMellinEquiv b N (expSchwartzToBLineSobolev b N φ)).fourierInv_derivLp k,
      hto] with ξ h1 h2
    rw [h1, h2]
  have hderiv_eq : (bLineMellinEquiv b N (expSchwartzToBLineSobolev b N φ)).derivLp k =
      bLineFourierEquiv (hg2k.toLp _) := by
    apply bLineFourierEquiv.symm.injective
    simp only [LinearIsometryEquiv.symm_apply_apply]
    apply Lp.ext
    filter_upwards [(bLineMellinEquiv b N (expSchwartzToBLineSobolev b N φ)).fourierInv_derivLp k,
      hto, hg2k.coeFn_toLp] with ξ h1 h2 h3
    rw [h1, h2, h3]
  rw [hderiv_eq]
  filter_upwards [coeFn_bLineFourierEquiv_of_integrable hg1 hg2k] with y hy
  rw [hy, mellin_eq_integral_logTransform]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [logTransformFun_def, Real.log_exp]
  ring

/-- Exponential-substitution form of the classical Mellin transform at any $s \in \mathbb{C}$:
$$\mathcal{M}(\phi)(s) = \int_{-\infty}^{\infty} \phi(e^\xi) e^{s \xi} \, d\xi.$$ -/
theorem mellin_eq_integral_exp (φ : ℝ → ℂ) (s : ℂ) :
    mellin φ s = ∫ ξ : ℝ, φ (Real.exp ξ) * Complex.exp (s * (ξ : ℂ)) := by
  have hs : s = (s.re : ℂ) + (s.im : ℂ) * Complex.I := (Complex.re_add_im s).symm
  conv_lhs => rw [hs]
  rw [mellin_eq_integral_logTransform]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [logTransformFun_def, Complex.ofReal_exp]
  have hexp : Complex.exp ((s.re * ξ : ℝ) : ℂ) * Complex.exp (Complex.I * (s.im : ℂ) * (ξ : ℂ)) =
      Complex.exp (s * (ξ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    conv_rhs => rw [hs]
    push_cast; ring
  calc
    Complex.exp ((s.re * ξ : ℝ) : ℂ) * φ (Real.exp ξ) *
        Complex.exp (Complex.I * (s.im : ℂ) * (ξ : ℂ))
        = φ (Real.exp ξ) *
          (Complex.exp ((s.re * ξ : ℝ) : ℂ) *
            Complex.exp (Complex.I * (s.im : ℂ) * (ξ : ℂ))) := by ring
    _ = φ (Real.exp ξ) * Complex.exp (s * (ξ : ℂ)) := by rw [hexp]

private lemma hasDerivAt_mellin_pow_of_hasExponentialDecayPosReal {φ : ℝ → ℂ}
    (hφ : HasExponentialDecayPosReal φ) (k : ℕ) (s : ℂ) :
    HasDerivAt
      (fun w : ℂ ↦ ∫ ξ : ℝ, ((ξ : ℂ) ^ k) * φ (Real.exp ξ) * Complex.exp (w * (ξ : ℂ)))
      (∫ ξ : ℝ, ((ξ : ℂ) ^ (k + 1)) * φ (Real.exp ξ) * Complex.exp (s * (ξ : ℂ))) s := by
  let c : ℝ := ‖s‖ + 1 + ((k + 1 : ℕ) : ℝ) + 1
  obtain ⟨C, hC⟩ := hφ.2.2 c 0
  have hC0 : 0 ≤ C := by
    have h0 := hC 0
    simp only [abs_zero, mul_zero, Real.exp_zero, one_mul, iteratedDeriv_zero] at h0
    exact (norm_nonneg _).trans h0
  let bound : ℝ → ℝ := fun ξ ↦ (C * ((k + 1).factorial : ℝ)) * Real.exp (-|ξ|)
  have hbound_int : Integrable bound volume := by
    have h1 : Integrable (fun ξ : ℝ ↦ Real.exp (-|ξ|)) volume := by
      have hpos : IntegrableOn (fun ξ : ℝ ↦ Real.exp (-ξ)) (Ici (0 : ℝ)) volume := by
        rw [integrableOn_Ici_iff_integrableOn_Ioi]
        simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
      have hneg : IntegrableOn (fun ξ : ℝ ↦ Real.exp ξ) (Iic (0 : ℝ)) volume := by
        simpa using integrableOn_exp_mul_Iic (a := 1) (by norm_num) 0
      rw [← integrableOn_univ, ← Iic_union_Ici (a := (0 : ℝ)), integrableOn_union]
      exact ⟨hneg.congr_fun (fun ξ hξ ↦ by simp [abs_of_nonpos hξ]) measurableSet_Iic,
        hpos.congr_fun (fun ξ hξ ↦ by simp [abs_of_nonneg hξ]) measurableSet_Ici⟩
    exact h1.const_mul _
  have hF_meas : ∀ᶠ w in 𝓝 s,
      AEStronglyMeasurable
        (fun ξ : ℝ ↦ ((ξ : ℂ) ^ k) * φ (Real.exp ξ) * Complex.exp (w * (ξ : ℂ))) volume := by
    filter_upwards with w
    exact (((Complex.continuous_ofReal.pow k).mul hφ.2.1.continuous).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
      |>.aestronglyMeasurable
  have hF_int : Integrable
      (fun ξ : ℝ ↦ ((ξ : ℂ) ^ k) * φ (Real.exp ξ) * Complex.exp (s * (ξ : ℂ))) volume := by
    have h1 := HasExponentialDecayPosReal.integrable_pow_mul_logTransform hφ s.re k
    refine (h1.norm).mono'
      ((((Complex.continuous_ofReal.pow k).mul hφ.2.1.continuous).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
        |>.aestronglyMeasurable) (ae_of_all _ fun ξ ↦ ?_)
    simp only [logTransformFun_def, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact le_of_eq (by ring)
  have hF'_meas : AEStronglyMeasurable
      (fun ξ : ℝ ↦ ((ξ : ℂ) ^ (k + 1)) * φ (Real.exp ξ) * Complex.exp (s * (ξ : ℂ))) volume :=
    (((Complex.continuous_ofReal.pow (k + 1)).mul hφ.2.1.continuous).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
      |>.aestronglyMeasurable
  have hderiv : ∀ᵐ ξ : ℝ ∂volume, ∀ w ∈ Metric.ball s 1,
      HasDerivAt
        (fun w : ℂ ↦ ((ξ : ℂ) ^ k) * φ (Real.exp ξ) * Complex.exp (w * (ξ : ℂ)))
        (((ξ : ℂ) ^ (k + 1)) * φ (Real.exp ξ) * Complex.exp (w * (ξ : ℂ))) w := by
    refine ae_of_all _ fun ξ w _ ↦ ?_
    have h1 : HasDerivAt (fun w : ℂ ↦ w * (ξ : ℂ)) (ξ : ℂ) w := by
      simpa using (hasDerivAt_id w).mul_const (ξ : ℂ)
    convert (h1.cexp).const_mul (((ξ : ℂ) ^ k) * φ (Real.exp ξ)) using 1
    rw [pow_succ]; ring
  have hdom : ∀ᵐ ξ : ℝ ∂volume, ∀ w ∈ Metric.ball s 1,
      ‖((ξ : ℂ) ^ (k + 1)) * φ (Real.exp ξ) * Complex.exp (w * (ξ : ℂ))‖ ≤ bound ξ := by
    refine ae_of_all _ fun ξ w hw ↦ ?_
    have hw_norm : ‖w‖ ≤ ‖s‖ + 1 := by
      have h1 : ‖w - s‖ < 1 := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hw
      have h2 := norm_add_le (w - s) s
      rw [sub_add_cancel] at h2
      linarith
    have hpow : |ξ| ^ (k + 1) ≤ ((k + 1).factorial : ℝ) * Real.exp (((k + 1 : ℕ) : ℝ) * |ξ|) := by
      have hsum := Real.pow_div_factorial_le_exp |ξ| (abs_nonneg ξ) (k + 1)
      have hfac : (0 : ℝ) < ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
      have h1 : |ξ| ^ (k + 1) ≤ ((k + 1).factorial : ℝ) * Real.exp |ξ| := by
        linarith [(div_le_iff₀ hfac).mp hsum]
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (le_mul_of_one_le_left (abs_nonneg ξ) hk1)) (by positivity))
    have hφ_bd : ‖φ (Real.exp ξ)‖ ≤ C * Real.exp (-c * |ξ|) := by
      have h0 := hC ξ; rw [iteratedDeriv_zero] at h0
      calc
        ‖φ (Real.exp ξ)‖ = Real.exp (-c * |ξ|) * (Real.exp (c * |ξ|) * ‖φ (Real.exp ξ)‖) := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
        _ ≤ Real.exp (-c * |ξ|) * C := mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le
        _ = C * Real.exp (-c * |ξ|) := mul_comm _ _
    have hexp_w : Real.exp (w.re * ξ) ≤ Real.exp ((‖s‖ + 1) * |ξ|) := by
      refine Real.exp_le_exp.mpr ?_
      calc
        w.re * ξ ≤ |w.re * ξ| := le_abs_self _
        _ = |w.re| * |ξ| := abs_mul _ _
        _ ≤ ‖w‖ * |ξ| := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm w) (abs_nonneg ξ)
        _ ≤ (‖s‖ + 1) * |ξ| := mul_le_mul_of_nonneg_right hw_norm (abs_nonneg ξ)
    simp only [bound, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    calc
      |ξ| ^ (k + 1) * ‖φ (Real.exp ξ)‖ * Real.exp (w.re * ξ)
          ≤ (((k + 1).factorial : ℝ) * Real.exp (((k + 1 : ℕ) : ℝ) * |ξ|)) *
            (C * Real.exp (-c * |ξ|)) * Real.exp ((‖s‖ + 1) * |ξ|) := by
            gcongr
      _ = (C * ((k + 1).factorial : ℝ)) *
            (Real.exp (((k + 1 : ℕ) : ℝ) * |ξ|) * Real.exp (-c * |ξ|) *
              Real.exp ((‖s‖ + 1) * |ξ|)) := by ring
      _ = (C * ((k + 1).factorial : ℝ)) * Real.exp (-|ξ|) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 2; dsimp [c]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s one_pos)
    hF_meas hF_int hF'_meas hdom hbound_int hderiv).2

/-- The classical Mellin transform of any $\phi \in \mathcal{S}_E(\mathbb{R}_{>0})$ is an entire
function on $\mathbb{C}$. -/
theorem differentiable_mellin_of_hasExponentialDecayPosReal {φ : ℝ → ℂ}
    (hφ : HasExponentialDecayPosReal φ) :
    Differentiable ℂ (mellin φ) := fun s ↦ by
  have h := hasDerivAt_mellin_pow_of_hasExponentialDecayPosReal hφ 0 s
  have hfun : (fun w : ℂ ↦ ∫ ξ : ℝ, ((ξ : ℂ) ^ 0) * φ (Real.exp ξ) * Complex.exp (w * (ξ : ℂ))) =
      mellin φ := by
    ext w; simp [mellin_eq_integral_exp]
  rw [hfun] at h
  exact h.differentiableAt

/-- For any $\phi \in \mathcal{S}_E(\mathbb{R}_{>0})$ and $k \in \mathbb{N}$, the $k$-th complex
derivative of $\mathcal{M}(\phi)$ satisfies
$$\partial_s^k \mathcal{M}(\phi)(s) = \mathcal{M}\big((\log t)^k \phi(t)\big)(s)$$
for every $s \in \mathbb{C}$. -/
theorem iteratedDeriv_mellin_of_hasExponentialDecayPosReal {φ : ℝ → ℂ}
    (hφ : HasExponentialDecayPosReal φ) (k : ℕ) (s : ℂ) :
    iteratedDeriv k (mellin φ) s =
      mellin (fun t ↦ ((Real.log t : ℂ) ^ k) * φ t) s := by
  have hgen : ∀ n : ℕ, ∀ w : ℂ, iteratedDeriv n (mellin φ) w =
      ∫ ξ : ℝ, ((ξ : ℂ) ^ n) * φ (Real.exp ξ) * Complex.exp (w * (ξ : ℂ)) := by
    intro n
    induction n with
    | zero => intro w; simp [mellin_eq_integral_exp]
    | succ m ih =>
      intro w
      rw [iteratedDeriv_succ, show iteratedDeriv m (mellin φ) =
          fun z : ℂ ↦ ∫ ξ : ℝ, ((ξ : ℂ) ^ m) * φ (Real.exp ξ) * Complex.exp (z * (ξ : ℂ)) from
        funext ih]
      exact (hasDerivAt_mellin_pow_of_hasExponentialDecayPosReal hφ m w).deriv
  rw [hgen k s, mellin_eq_integral_exp]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp [Real.log_exp]

/-- Literal derivative compatibility on $\mathcal{S}_E(\mathbb{R}_{>0})$: for every $0 \le k \le N$,
the $k$-th derivative component of `bLineMellinEquiv b N` applied to $\phi$ represents the
actual complex derivative $y \mapsto (\partial_s^k \mathcal{M}(\phi))(b + iy)$ almost everywhere
on the $b$-line. -/
theorem coeFn_derivLp_bLineMellinEquiv_expSchwartz_iteratedDeriv {b : ℝ} {N : ℕ}
    (φ : expSchwartzSubmodule) (k : Fin (N + 1)) :
    ((bLineMellinEquiv b N (expSchwartzToBLineSobolev b N φ)).derivLp k : ℝ → ℂ)
      =ᵐ[mellinVerticalMeasure]
      fun y : ℝ ↦ iteratedDeriv (k : ℕ) (mellin φ.1) ((b : ℂ) + (y : ℂ) * Complex.I) := by
  filter_upwards [coeFn_derivLp_bLineMellinEquiv_expSchwartz (b := b) (N := N) φ k] with y hy
  rw [hy, iteratedDeriv_mellin_of_hasExponentialDecayPosReal (mem_expSchwartzSubmodule.mp φ.2)]

/-- Uniqueness of the continuous extension of the Mellin transform from
$\mathcal{S}_E(\mathbb{R}_{>0})$ to $W_b^{2N, 2}(\mathbb{R}_{>0})$. -/
theorem eq_bLineMellinEquiv_of_eq_on_expSchwartz {b : ℝ} {N : ℕ}
    {T : BLineSobolevSpace b N →L[ℂ] BLineHardySobolev b N}
    (hT : ∀ φ : expSchwartzSubmodule,
      T (expSchwartzToBLineSobolev b N φ) = bLineMellinEquiv b N (expSchwartzToBLineSobolev b N φ))
    (f : BLineSobolevSpace b N) :
    T f = bLineMellinEquiv b N f := by
  have heq : (T : BLineSobolevSpace b N → BLineHardySobolev b N) = bLineMellinEquiv b N :=
    (denseRange_expSchwartzToBLineSobolev b N).equalizer T.continuous
      (bLineMellinEquiv b N).continuous (funext hT)
  exact congrFun heq f

/-- Density of $\mathcal{M}(\mathcal{S}_E(\mathbb{R}_{>0}))$ in
$\mathrm{HS}_b^{2N, 2}(\mathbb{C})$. -/
theorem denseRange_bLineMellin_expSchwartz (b : ℝ) (N : ℕ) :
    DenseRange (fun φ : expSchwartzSubmodule ↦
      bLineMellinEquiv b N (expSchwartzToBLineSobolev b N φ)) :=
  (bLineMellinEquiv b N).surjective.denseRange.comp
    (denseRange_expSchwartzToBLineSobolev b N) (bLineMellinEquiv b N).continuous

/-- The closed subspace $\mathrm{HS}_b^{2N, 2}(\mathbb{C}, (1/a, +\infty))$ defined as the
closure in $\mathrm{HS}_b^{2N, 2}(\mathbb{C})$ of
$\mathcal{M}(\mathcal{S}_E(\mathbb{R}_{>0}, (1/a, +\infty)))$. -/
def bLineHardySobolevUpperSubmodule (b : ℝ) (N : ℕ) (a : ℝ) :
    Submodule ℂ (BLineHardySobolev b N) :=
  (bLineSobolevUpperSubmodule b N a).map (bLineMellinEquiv b N).toLinearMap

theorem bLineHardySobolevUpperSubmodule_def (b : ℝ) (N : ℕ) (a : ℝ) :
    bLineHardySobolevUpperSubmodule b N a =
      (bLineSobolevUpperSubmodule b N a).map (bLineMellinEquiv b N).toLinearMap := rfl

/-- Characterization of $\mathrm{HS}_b^{2N, 2}(\mathbb{C}, (1/a, +\infty))$: it equals the
topological closure of $\mathcal{M}(\mathcal{S}_E(\mathbb{R}_{>0}, (1/a, +\infty)))$ in
$\mathrm{HS}_b^{2N, 2}(\mathbb{C})$. -/
theorem closure_mellin_expSchwartzUpper_eq (b : ℝ) (N : ℕ) (a : ℝ) :
    closure ((bLineMellinEquiv b N) ''
        (expSchwartzUpperSubmodule b N a : Set (BLineSobolevSpace b N))) =
      (bLineHardySobolevUpperSubmodule b N a : Set (BLineHardySobolev b N)) := by
  have heq : ((bLineMellinEquiv b N) ''
      (expSchwartzUpperSubmodule b N a : Set (BLineSobolevSpace b N))) =
      (bLineMellinEquiv b N).toHomeomorph ''
        (expSchwartzUpperSubmodule b N a : Set (BLineSobolevSpace b N)) := rfl
  rw [heq, ← (bLineMellinEquiv b N).toHomeomorph.image_closure,
    closure_expSchwartzUpper_eq_upperSubmodule b N a]
  rfl

/-- Closed-support (`tsupport`) version of `closure_mellin_expSchwartzUpper_eq`. -/
theorem closure_mellin_expSchwartzTsupportUpper_eq (b : ℝ) (N : ℕ) (a : ℝ) :
    closure ((bLineMellinEquiv b N) ''
        (expSchwartzTsupportUpperSubmodule b N a : Set (BLineSobolevSpace b N))) =
      (bLineHardySobolevUpperSubmodule b N a : Set (BLineHardySobolev b N)) := by
  have heq : ((bLineMellinEquiv b N) ''
      (expSchwartzTsupportUpperSubmodule b N a : Set (BLineSobolevSpace b N))) =
      (bLineMellinEquiv b N).toHomeomorph ''
        (expSchwartzTsupportUpperSubmodule b N a : Set (BLineSobolevSpace b N)) := rfl
  rw [heq, ← (bLineMellinEquiv b N).toHomeomorph.image_closure,
    closure_expSchwartzTsupportUpper_eq_upperSubmodule b N a]
  rfl

/-- The subspace `bLineHardySobolevUpperSubmodule b N a` is closed in
`BLineHardySobolev b N`. -/
theorem isClosed_bLineHardySobolevUpperSubmodule (b : ℝ) (N : ℕ) (a : ℝ) :
    IsClosed (bLineHardySobolevUpperSubmodule b N a : Set (BLineHardySobolev b N)) := by
  rw [← closure_mellin_expSchwartzUpper_eq b N a]
  exact isClosed_closure

/-- Completeness of `bLineHardySobolevUpperSubmodule b N a`. -/
instance instCompleteSpace_bLineHardySobolevUpperSubmodule (b : ℝ) (N : ℕ) (a : ℝ) :
    CompleteSpace (bLineHardySobolevUpperSubmodule b N a) :=
  (isClosed_bLineHardySobolevUpperSubmodule b N a).completeSpace_coe

/-- Isometric isomorphism $M_{\rho_{a,+}} W_b^{2N, 2}(\mathbb{R}_{>0}) \simeq_{\ell i}
\mathrm{HS}_b^{2N, 2}(\mathbb{C}, (1/a, +\infty))$ induced by the Mellin transform. -/
def bLineMellinUpperEquiv (b : ℝ) (N : ℕ) (a : ℝ) :
    bLineSobolevUpperSubmodule b N a ≃ₗᵢ[ℂ] bLineHardySobolevUpperSubmodule b N a where
  toFun f := ⟨bLineMellinEquiv b N f.1, ⟨f.1, f.2, rfl⟩⟩
  invFun Φ := ⟨(bLineMellinEquiv b N).symm Φ.1, by
    rcases Φ.2 with ⟨f, hf, hfeq⟩
    simpa [← hfeq] using hf⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv f := Subtype.ext ((bLineMellinEquiv b N).symm_apply_apply f.1)
  right_inv Φ := Subtype.ext ((bLineMellinEquiv b N).apply_symm_apply Φ.1)
  norm_map' f := (bLineMellinEquiv b N).norm_map f.1

/-- Underlying `BLineHardySobolev b N` coercion of `bLineMellinUpperEquiv`. -/
@[simp]
theorem bLineMellinUpperEquiv_coe (b : ℝ) (N : ℕ) (a : ℝ)
    (f : bLineSobolevUpperSubmodule b N a) :
    (bLineMellinUpperEquiv b N a f : BLineHardySobolev b N) = bLineMellinEquiv b N f.1 := rfl

end BLineMellinIsometry

end HardySobolev
