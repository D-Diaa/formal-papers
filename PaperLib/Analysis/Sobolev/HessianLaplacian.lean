/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Calderón–Zygmund Hessian–Laplacian Estimates on Finite-Dimensional Inner Product Spaces

This module defines the real `L²` Hessian Fourier multiplier `hessianReal v w` on an arbitrary
finite-dimensional real inner product space `E` and proves the Calderón–Zygmund `Lᵖ` bound
(`1 < p < ∞`), the Plancherel `L²` energy bound over any finite orthonormal basis, the
identification `∂_v ∂_w u = hessianReal v w (Δ u)` in `L²(E)` without requiring `u ∈ L²(E)`,
the exact `L²` Hessian–Laplacian energy identity, and the Calderón–Zygmund `Lᵖ` Hessian–Laplacian
comparison inequality, all proved under standard Lean axioms.

## Main definitions

* `PaperLib.Sobolev.hessianReal`: the real `L²(E)` Hessian Fourier multiplier
  `f ↦ Re(T_{m_{v,w}}(f_ℂ))` with symbol `ξ ↦ ⟪ξ, v⟫_ℝ * ⟪ξ, w⟫_ℝ / ‖ξ‖²`.

## Main results

* `PaperLib.Sobolev.exists_eLpNorm_hessianReal_le`: Calderón–Zygmund `Lᵖ` boundedness of
  `hessianReal v w` for `1 < p < ∞`.
* `PaperLib.Sobolev.sum_norm_hessianReal_sq_le`: Plancherel `L²` energy bound
  `∑ i j, ‖hessianReal (b i) (b j) f‖² ≤ ‖f‖²` for any finite orthonormal basis `b`.
* `PaperLib.Sobolev.laplacian_eq_sum_fderiv_basis`: coordinate representation of the Laplacian
  `Δ u x = ∑ k, fderiv ℝ (fun y ↦ fderiv ℝ u y (b k)) x (b k)` in any finite orthonormal basis.
* `PaperLib.Sobolev.memLp_and_toLp_secondDeriv_eq_hessianReal_laplacian`: `L²(E)` identification
  `∂_v ∂_w u = hessianReal v w (Δ u)` for `u ∈ C²(E, ℝ)` with `∇u, Δ u ∈ L²(E)`.
* `PaperLib.Sobolev.sum_integral_secondDeriv_sq_eq_integral_laplacian_sq`: exact `L²`
  Hessian–Laplacian energy identity `∑ i j, ∫ (∂_{b_i} ∂_{b_j} u)² = ∫ (Δ u)²`.
* `PaperLib.Sobolev.exists_eLpNorm_secondDeriv_le_laplacian`: Calderón–Zygmund `Lᵖ`
  Hessian–Laplacian comparison for `1 < p < ∞`.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, 2010 (DOI: `10.1007/978-0-387-70914-7`).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society,
  2010 (DOI: `10.1090/gsm/019`).
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, 2014
  (DOI: `10.1007/978-1-4939-1194-3`).
-/

public section

noncomputable section

namespace PaperLib.Sobolev

open ContinuousLinearMap Filter FourierTransform InnerProductSpace Laplacian MeasureTheory Module
  Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv NNReal RealInnerProductSpace SchwartzMap

section LaplacianBasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Coordinate representation of the Laplacian in any finite orthonormal basis `b`:
`Δ u x = ∑ k, fderiv ℝ (fun y ↦ fderiv ℝ u y (b k)) x (b k)`. -/
theorem laplacian_eq_sum_fderiv_basis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {u : E → ℝ} (hu : ContDiff ℝ 2 u) (x : E) :
    Δ u x = ∑ k : ι, fderiv ℝ (fun y ↦ fderiv ℝ u y (b k)) x (b k) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [laplacian_eq_sum_fderiv_fderiv_apply b hd]

end LaplacianBasis

section HessianLaplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The real `L²(E)` Hessian Fourier multiplier `f ↦ Re(T_{m_{v,w}}(f_ℂ))` with symbol
`ξ ↦ ⟪ξ, v⟫_ℝ * ⟪ξ, w⟫_ℝ / ‖ξ‖²`. -/
@[expose] def hessianReal (v w : E) :
    Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  (Complex.reCLM.compLpL 2 (volume : Measure E)).comp
    (((Lp.fourierMultiplierCLM ℂ (TauCeti.hessianSymbolLp v w)).restrictScalars ℝ).comp
      (Complex.ofRealCLM.compLpL 2 (volume : Measure E)))

/-- Definition unfolding lemma for `hessianReal`. -/
lemma hessianReal_def (v w : E) :
    hessianReal v w =
      (Complex.reCLM.compLpL 2 (volume : Measure E)).comp
        (((Lp.fourierMultiplierCLM ℂ (TauCeti.hessianSymbolLp v w)).restrictScalars ℝ).comp
          (Complex.ofRealCLM.compLpL 2 (volume : Measure E))) := rfl

/-- Evaluation of `hessianReal v w` on an `L²(E, ℝ)` function. -/
@[simp, grind =]
lemma hessianReal_apply (v w : E) (f : Lp ℝ 2 (volume : Measure E)) :
    hessianReal v w f =
      Complex.reCLM.compLpL 2 (volume : Measure E)
        (Lp.fourierMultiplierCLM ℂ (TauCeti.hessianSymbolLp v w)
          (Complex.ofRealCLM.compLpL 2 (volume : Measure E) f)) := rfl

private lemma hessianSymbolLp_zero :
    TauCeti.hessianSymbolLp (0 : E) (0 : E) = 0 := by
  refine Lp.ext ?_
  filter_upwards [TauCeti.coeFn_hessianSymbolLp (0 : E) (0 : E), Lp.coeFn_zero ℂ ⊤ volume]
    with x hx h0
  rw [hx, h0, TauCeti.hessianSymbol_apply]
  simp

/-- Calderón–Zygmund `Lᵖ` bound for `hessianReal` for every `1 < p < ∞`. -/
theorem exists_eLpNorm_hessianReal_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (v w : E) (f : Lp ℝ 2 (volume : Measure E)),
      eLpNorm (hessianReal v w f) p volume ≤ C * ‖v‖₊ * ‖w‖₊ * eLpNorm f p volume := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨1, zero_lt_one, fun v w f ↦ ?_⟩
    have hv0 : v = 0 := Subsingleton.elim v 0
    have hw0 : w = 0 := Subsingleton.elim w 0
    have hzero : hessianReal v w f = 0 := by
      rw [hv0, hw0, hessianReal_apply, hessianSymbolLp_zero]
      simp [map_zero]
    have h0ae : (hessianReal v w f : E → ℝ) =ᵐ[volume] 0 := by
      rw [hzero]
      exact Lp.coeFn_zero ℝ 2 volume
    rw [eLpNorm_congr_ae h0ae, eLpNorm_zero]
    exact zero_le
  · obtain ⟨C₀, hC₀⟩ := TauCeti.exists_eLpNorm_rieszTransform_le (E := E) (F := ℂ) hp hp_top
    refine ⟨max (C₀ * C₀) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun v w f ↦ ?_⟩
    set fc := Complex.ofRealCLM.compLpL 2 (volume : Measure E) f
    set Mf := Lp.fourierMultiplierCLM ℂ (TauCeti.hessianSymbolLp v w) fc
    have hre : eLpNorm (hessianReal v w f) p volume ≤ eLpNorm Mf p volume := by
      refine eLpNorm_mono_ae (Lp.aestronglyMeasurable (hessianReal v w f)) ?_
      filter_upwards [Complex.reCLM.coeFn_compLpL Mf] with x hx
      rw [hessianReal_apply, hx, Complex.reCLM_apply, Real.norm_eq_abs]
      exact Complex.abs_re_le_norm (Mf x)
    have hriesz : Mf = -TauCeti.rieszTransform ℂ v (TauCeti.rieszTransform ℂ w fc) := by
      rw [TauCeti.rieszTransform_rieszTransform_apply, neg_neg]
    have hMf : eLpNorm Mf p volume =
        eLpNorm (TauCeti.rieszTransform ℂ v (TauCeti.rieszTransform ℂ w fc)) p volume := by
      rw [hriesz]
      exact (eLpNorm_congr_ae (Lp.coeFn_neg _)).trans (eLpNorm_neg _ p volume)
    have hfc : eLpNorm fc p volume = eLpNorm f p volume := by
      refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable fc) (Lp.aestronglyMeasurable f) ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL f] with x hx
      rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]
    have h1 := hC₀ v (TauCeti.rieszTransform ℂ w fc)
    have h2 := hC₀ w fc
    calc eLpNorm (hessianReal v w f) p volume
        ≤ eLpNorm Mf p volume := hre
      _ = eLpNorm (TauCeti.rieszTransform ℂ v (TauCeti.rieszTransform ℂ w fc)) p volume := hMf
      _ ≤ (C₀ : ℝ≥0∞) * ‖v‖₊ * eLpNorm (TauCeti.rieszTransform ℂ w fc) p volume := h1
      _ ≤ (C₀ : ℝ≥0∞) * ‖v‖₊ * ((C₀ : ℝ≥0∞) * ‖w‖₊ * eLpNorm fc p volume) := by gcongr
      _ = ((C₀ * C₀ : ℝ≥0) : ℝ≥0∞) * ‖v‖₊ * ‖w‖₊ * eLpNorm f p volume := by
          rw [hfc, ENNReal.coe_mul]; ring
      _ ≤ ((max (C₀ * C₀) 1 : ℝ≥0) : ℝ≥0∞) * ‖v‖₊ * ‖w‖₊ * eLpNorm f p volume := by
          have hle : C₀ * C₀ ≤ max (C₀ * C₀) 1 := le_max_left _ _
          gcongr

private lemma integrable_hessian_symbol_sq_mul_norm_sq
    (g : Lp ℂ 2 (volume : Measure E)) (v w : E) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    Integrable (fun ξ : E ↦ ((⟪ξ, v⟫_ℝ * ⟪ξ, w⟫_ℝ / ‖ξ‖ ^ 2) ^ 2) * ‖g ξ‖ ^ 2) := by
  have hbd : ∀ ξ : E,
      ‖((⟪ξ, v⟫_ℝ * ⟪ξ, w⟫_ℝ / ‖ξ‖ ^ 2) ^ 2) * ‖g ξ‖ ^ 2‖ ≤ ‖g ξ‖ ^ 2 := fun ξ ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq1 : |⟪ξ, v⟫_ℝ * ⟪ξ, w⟫_ℝ| ≤ ‖ξ‖ ^ 2 := by
      rw [abs_mul, sq]
      have h1 : |⟪ξ, v⟫_ℝ| ≤ ‖ξ‖ := by
        simpa [hv] using abs_real_inner_le_norm ξ v
      have h2 : |⟪ξ, w⟫_ℝ| ≤ ‖ξ‖ := by
        simpa [hw] using abs_real_inner_le_norm ξ w
      exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
    have hfrac : (⟪ξ, v⟫_ℝ * ⟪ξ, w⟫_ℝ / ‖ξ‖ ^ 2) ^ 2 ≤ 1 := by
      by_cases h0 : ‖ξ‖ = 0
      · simp [h0]
      · rw [div_pow, div_le_one (by positivity), ← sq_abs (⟪ξ, v⟫_ℝ * ⟪ξ, w⟫_ℝ)]
        exact pow_le_pow_left₀ (abs_nonneg _) hsq1 2
    exact mul_le_of_le_one_left (sq_nonneg _) hfrac
  have hm1 : Measurable (fun ξ : E ↦ (⟪ξ, v⟫_ℝ * ⟪ξ, w⟫_ℝ / ‖ξ‖ ^ 2) ^ 2) := by fun_prop
  exact ((Lp.memLp g).norm.integrable_sq).mono'
    (hm1.aestronglyMeasurable.mul (Lp.memLp g).norm.integrable_sq.aestronglyMeasurable)
    (Eventually.of_forall hbd)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma sum_inner_basis_sq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (ξ : E) :
    ∑ i : ι, ⟪ξ, b i⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 := by
  have h := b.sum_sq_norm_inner_right ξ
  simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma sum_hessian_symbol_basis_sq_eq_one {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {ξ : E} (h0 : ‖ξ‖ ≠ 0) :
    ∑ i : ι, ∑ j : ι, (⟪ξ, b i⟫_ℝ * ⟪ξ, b j⟫_ℝ / ‖ξ‖ ^ 2) ^ 2 = 1 := by
  have hnorm_sq : ∑ i : ι, ⟪ξ, b i⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 := sum_inner_basis_sq b ξ
  have h1 : ∀ i j : ι, (⟪ξ, b i⟫_ℝ * ⟪ξ, b j⟫_ℝ / ‖ξ‖ ^ 2) ^ 2 =
      ⟪ξ, b i⟫_ℝ ^ 2 * ⟪ξ, b j⟫_ℝ ^ 2 / (‖ξ‖ ^ 2) ^ 2 := fun i j ↦ by ring
  simp_rw [h1, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, hnorm_sq]
  field_simp [h0]

/-- Plancherel `L²` energy bound for `hessianReal`:
`∑ i j, ‖hessianReal (b i) (b j) f‖² ≤ ‖f‖²` for any finite orthonormal basis `b`. -/
theorem sum_norm_hessianReal_sq_le {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (f : Lp ℝ 2 (volume : Measure E)) :
    ∑ i : ι, ∑ j : ι, ‖hessianReal (b i) (b j) f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  set fc := Complex.ofRealCLM.compLpL 2 (volume : Measure E) f
  have hfc_norm : ‖fc‖ = ‖f‖ := by
    have hsq : ‖fc‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq fc, ← Lp.integral_norm_sq_eq_norm_sq f]
      refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL f] with x hx
      rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]
    nlinarith [norm_nonneg fc, norm_nonneg f]
  have hterm : ∀ i j : ι, ‖hessianReal (b i) (b j) f‖ ^ 2 ≤
      ∫ ξ : E, ((⟪ξ, b i⟫_ℝ * ⟪ξ, b j⟫_ℝ / ‖ξ‖ ^ 2) ^ 2) * ‖(𝓕 fc) ξ‖ ^ 2 := fun i j ↦ by
    set Mf := Lp.fourierMultiplierCLM ℂ (TauCeti.hessianSymbolLp (b i) (b j)) fc
    have hre : ‖hessianReal (b i) (b j) f‖ ^ 2 ≤ ‖Mf‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (hessianReal (b i) (b j) f),
        ← Lp.integral_norm_sq_eq_norm_sq Mf]
      refine integral_mono_ae (Lp.memLp _).norm.integrable_sq (Lp.memLp _).norm.integrable_sq ?_
      filter_upwards [Complex.reCLM.coeFn_compLpL Mf] with x hx
      rw [hessianReal_apply, hx, Complex.reCLM_apply, Real.norm_eq_abs, sq_abs,
        ← sq_abs (Mf x).re]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (Mf x)) 2
    refine hre.trans_eq ?_
    rw [← Lp.norm_fourier_eq Mf, ← Lp.integral_norm_sq_eq_norm_sq (𝓕 Mf)]
    refine integral_congr_ae ?_
    have hFM : 𝓕 Mf = TauCeti.hessianSymbolLp (b i) (b j) • 𝓕 fc :=
      Lp.fourier_fourierMultiplierCLM _ _
    filter_upwards [TauCeti.coeFn_hessianSymbolLp (b i) (b j),
      Lp.coeFn_lpSMul (r := 2) (TauCeti.hessianSymbolLp (b i) (b j)) (𝓕 fc)] with ξ hsym hsmul
    rw [hFM, hsmul, Pi.smul_apply', hsym]
    simp only [smul_eq_mul, norm_mul, mul_pow]
    congr 1
    simp [TauCeti.hessianSymbol_apply, Complex.norm_real, div_pow, mul_pow]
  have hint : ∀ i j : ι, Integrable
      (fun ξ : E ↦ ((⟪ξ, b i⟫_ℝ * ⟪ξ, b j⟫_ℝ / ‖ξ‖ ^ 2) ^ 2) * ‖(𝓕 fc) ξ‖ ^ 2) :=
    fun i j ↦ integrable_hessian_symbol_sq_mul_norm_sq (𝓕 fc) (b i) (b j)
      (b.orthonormal.1 i) (b.orthonormal.1 j)
  have hsum_j : ∀ i : ι, (∑ j : ι, ∫ ξ : E,
      ((⟪ξ, b i⟫_ℝ * ⟪ξ, b j⟫_ℝ / ‖ξ‖ ^ 2) ^ 2) * ‖(𝓕 fc) ξ‖ ^ 2) =
      ∫ ξ : E, ∑ j : ι, ((⟪ξ, b i⟫_ℝ * ⟪ξ, b j⟫_ℝ / ‖ξ‖ ^ 2) ^ 2) * ‖(𝓕 fc) ξ‖ ^ 2 := fun i ↦
    (integral_finsetSum _ fun j _ ↦ hint i j).symm
  calc ∑ i : ι, ∑ j : ι, ‖hessianReal (b i) (b j) f‖ ^ 2
      ≤ ∑ i : ι, ∑ j : ι, ∫ ξ : E,
          ((⟪ξ, b i⟫_ℝ * ⟪ξ, b j⟫_ℝ / ‖ξ‖ ^ 2) ^ 2) * ‖(𝓕 fc) ξ‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = ∫ ξ : E, (∑ i : ι, ∑ j : ι,
          (⟪ξ, b i⟫_ℝ * ⟪ξ, b j⟫_ℝ / ‖ξ‖ ^ 2) ^ 2) * ‖(𝓕 fc) ξ‖ ^ 2 := by
        simp_rw [hsum_j, ← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
        congr 1; ext ξ; simp only [Finset.sum_mul]
    _ ≤ ∫ ξ : E, ‖(𝓕 fc) ξ‖ ^ 2 := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
          (Lp.memLp (𝓕 fc)).norm.integrable_sq (Eventually.of_forall fun ξ ↦ ?_)
        dsimp only
        by_cases h0 : ‖ξ‖ = 0
        · simp [h0]
        · rw [sum_hessian_symbol_basis_sq_eq_one b h0, one_mul]
    _ = ‖f‖ ^ 2 := by rw [Lp.integral_norm_sq_eq_norm_sq, Lp.norm_fourier_eq, hfc_norm]

private lemma integral_schwartz_mul_lineDeriv_eq_neg (φ : 𝓢(E, ℝ))
    (hφc : HasCompactSupport (φ : E → ℝ)) {f : E → ℝ} (hf : ContDiff ℝ 1 f) (v : E) :
    ∫ x, lineDeriv ℝ (φ : E → ℝ) x v * f x =
      -∫ x, (φ : E → ℝ) x * fderiv ℝ f x v := by
  have hφ_ld : (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v) =
      fun x ↦ fderiv ℝ (φ : E → ℝ) x v :=
    funext fun x ↦ (φ.differentiableAt (x := x)).lineDeriv_eq_fderiv
  have hφ' : Continuous fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v := by
    rw [hφ_ld]; exact ((φ.smooth ⊤).continuous_fderiv (by simp)).clm_apply continuous_const
  have hφc' : HasCompactSupport fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v := by
    rw [hφ_ld]
    exact (hφc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ ↦ L v) rfl
  have hf' : Continuous fun x ↦ fderiv ℝ f x v :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure E))
    (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := (φ : E → ℝ))
    (f' := fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v)
    (g := f) (g' := fun x ↦ fderiv ℝ f x v)
    (by simpa [ContinuousLinearMap.mul_apply', Pi.mul_def] using
      (hφ'.mul hf.continuous).integrable_of_hasCompactSupport (μ := volume) hφc'.mul_right)
    (by simpa [ContinuousLinearMap.mul_apply', Pi.mul_def] using
      (φ.continuous.mul hf').integrable_of_hasCompactSupport (μ := volume) hφc.mul_right)
    (by simpa [ContinuousLinearMap.mul_apply', Pi.mul_def] using
      (φ.continuous.mul hf.continuous).integrable_of_hasCompactSupport (μ := volume) hφc.mul_right)
    (fun x _ ↦ by
      rw [congrFun hφ_ld x]; exact φ.differentiableAt.hasFDerivAt.hasLineDerivAt v)
    (fun x _ ↦ ((hf.differentiable one_ne_zero x).hasFDerivAt).hasLineDerivAt v)
  simp only [ContinuousLinearMap.mul_apply'] at h
  linarith

private lemma ae_eq_of_integral_schwartz_eq {f₁ f₂ : E → ℂ}
    (h₁ : LocallyIntegrable f₁ volume) (h₂ : LocallyIntegrable f₂ volume)
    (h : ∀ φ : 𝓢(E, ℂ), ∫ ξ, φ ξ • f₁ ξ = ∫ ξ, φ ξ • f₂ ξ) :
    f₁ =ᵐ[volume] f₂ := by
  refine (ae_eq_zero_of_integral_contDiff_smul_eq_zero (h₁.sub h₂) fun ψ hψ hψc ↦ ?_).mono
    fun ξ hξ ↦ sub_eq_zero.1 hξ
  have hi₁ := h₁.integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
  have hi₂ := h₂.integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
  have hsub : (fun ξ ↦ ψ ξ • (f₁ - f₂) ξ) = fun ξ ↦ ψ ξ • f₁ ξ - ψ ξ • f₂ ξ :=
    funext fun ξ ↦ by simp only [Pi.sub_apply, smul_sub]
  rw [hsub, integral_sub hi₁ hi₂, sub_eq_zero]
  have hψ1 : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hψc.comp_left rfl
  have hψ2 : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ) := by fun_prop
  have hconv : ∀ f : E → ℂ,
      ∫ ξ, ψ ξ • f ξ = ∫ ξ, (hψ1.toSchwartzMap hψ2) ξ • f ξ := fun f ↦
    integral_congr_ae (Eventually.of_forall fun ξ ↦ by
      dsimp only
      rw [HasCompactSupport.toSchwartzMap_toFun, Function.comp_apply, Complex.ofRealCLM_apply,
        Complex.real_smul, smul_eq_mul])
  rw [hconv f₁, hconv f₂, h (hψ1.toSchwartzMap hψ2)]

private def hessianComplex (v w : E) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  Lp.fourierMultiplierCLM ℂ (TauCeti.hessianSymbolLp v w)

private lemma hessianReal_eq_re_hessianComplex (v w : E) (f : Lp ℝ 2 (volume : Measure E)) :
    hessianReal v w f =
      Complex.reCLM.compLpL 2 (volume : Measure E)
        (hessianComplex v w (Complex.ofRealCLM.compLpL 2 (volume : Measure E) f)) := rfl

private lemma secondDeriv_distributional_fourier_bridge [Nontrivial E] {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hdu2 : MemLp (fderiv ℝ u) 2 volume) (hΔ2 : MemLp (Δ u) 2 volume)
    (v w : E) (hdw : MemLp (fun x ↦ fderiv ℝ u x w) 2 volume) :
    ((∂_{v} ((Complex.ofRealCLM.compLpL 2 volume (hdw.toLp _)) : 𝓢'(E, ℂ))) : 𝓢'(E, ℂ)) =
      ((hessianComplex v w (Complex.ofRealCLM.compLpL 2 volume (hΔ2.toLp (Δ u))) :
        Lp ℂ 2 volume) : 𝓢'(E, ℂ)) := by
  let b := stdOrthonormalBasis ℝ E
  let d : E → E → ℝ := fun z x ↦ fderiv ℝ u x z
  have hd2 : ∀ z : E, MemLp (d z) 2 volume := fun z ↦
    (ContinuousLinearMap.apply ℝ ℝ z).comp_memLp' hdu2
  let dLp : E → Lp ℂ 2 (volume : Measure E) :=
    fun z ↦ Complex.ofRealCLM.compLpL 2 volume ((hd2 z).toLp (d z))
  let ΔLp : Lp ℂ 2 (volume : Measure E) :=
    Complex.ofRealCLM.compLpL 2 volume (hΔ2.toLp (Δ u))
  have hd_cd : ∀ z : E, ContDiff ℝ 1 (d z) := fun z ↦
    (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hdLp_eval : ∀ (z : E) (φ : 𝓢(E, ℝ)),
      ((dLp z : 𝓢'(E, ℂ))) (φ.postcompCLM Complex.ofRealCLM) =
        ((∫ x, (φ : E → ℝ) x * d z x : ℝ) : ℂ) := fun z φ ↦ by
    rw [Lp.toTemperedDistribution_apply]
    have hint : Integrable (fun x ↦ (φ : E → ℝ) x * d z x) volume :=
      (φ.memLp 2).integrable_mul (hd2 z)
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL ((hd2 z).toLp (d z)), (hd2 z).coeFn_toLp]
      with x hx1 hx2
    dsimp only [dLp]
    rw [SchwartzMap.postcompCLM_apply, hx1, hx2, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul]
  have hΔLp_eval : ∀ φ : 𝓢(E, ℝ),
      ((ΔLp : 𝓢'(E, ℂ))) (φ.postcompCLM Complex.ofRealCLM) =
        ((∫ x, (φ : E → ℝ) x * Δ u x : ℝ) : ℂ) := fun φ ↦ by
    rw [Lp.toTemperedDistribution_apply]
    have hint : Integrable (fun x ↦ (φ : E → ℝ) x * Δ u x) volume :=
      (φ.memLp 2).integrable_mul hΔ2
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (hΔ2.toLp (Δ u)), hΔ2.coeFn_toLp]
      with x hx1 hx2
    dsimp only [ΔLp]
    rw [SchwartzMap.postcompCLM_apply, hx1, hx2, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul]
  have hcomm_dist : ∀ m z : E,
      (∂_{m} (dLp z : 𝓢'(E, ℂ))) = (∂_{z} (dLp m : 𝓢'(E, ℂ))) := by
    intro m z
    refine TemperedDistribution.ext_real fun φ hφc ↦ ?_
    rw [TemperedDistribution.lineDerivOp_apply_apply, TemperedDistribution.lineDerivOp_apply_apply,
      TauCeti.lineDerivOp_postcompCLM, TauCeti.lineDerivOp_postcompCLM,
      map_neg, map_neg, hdLp_eval z, hdLp_eval m]
    congr 2
    simp_rw [SchwartzMap.lineDerivOp_apply]
    rw [integral_schwartz_mul_lineDeriv_eq_neg φ hφc (hd_cd z),
      integral_schwartz_mul_lineDeriv_eq_neg φ hφc (hd_cd m)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hd_at := ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
    have h1 : fderiv ℝ (d z) x m = fderiv ℝ (fderiv ℝ u) x m z := by
      have : d z = fun y ↦ (fderiv ℝ u y) z := rfl
      rw [this, fderiv_clm_apply hd_at (differentiableAt_const _)]
      simp
    have h2 : fderiv ℝ (d m) x z = fderiv ℝ (fderiv ℝ u) x z m := by
      have : d m = fun y ↦ (fderiv ℝ u y) m := rfl
      rw [this, fderiv_clm_apply hd_at (differentiableAt_const _)]
      simp
    dsimp only
    rw [h1, h2, (hu.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq]
  have hsum_dist :
      (∑ k : Fin (finrank ℝ E), ∂_{b k} (dLp (b k) : 𝓢'(E, ℂ))) = (ΔLp : 𝓢'(E, ℂ)) := by
    refine TemperedDistribution.ext_real fun φ hφc ↦ ?_
    rw [sum_apply, hΔLp_eval]
    simp_rw [TemperedDistribution.lineDerivOp_apply_apply, TauCeti.lineDerivOp_postcompCLM,
      map_neg, hdLp_eval, SchwartzMap.lineDerivOp_apply]
    have hterm : ∀ k : Fin (finrank ℝ E),
        -((∫ x, lineDeriv ℝ (φ : E → ℝ) x (b k) * d (b k) x : ℝ) : ℂ) =
          ((∫ x, (φ : E → ℝ) x * fderiv ℝ (d (b k)) x (b k) : ℝ) : ℂ) :=
      fun k ↦ by
        rw [integral_schwartz_mul_lineDeriv_eq_neg φ hφc (hd_cd (b k)), Complex.ofReal_neg, neg_neg]
    simp_rw [hterm, ← Complex.ofReal_sum]
    congr 1
    have hint : ∀ k : Fin (finrank ℝ E),
        Integrable (fun x ↦ (φ : E → ℝ) x * fderiv ℝ (d (b k)) x (b k)) volume :=
      fun k ↦ (φ.continuous.mul (((hd_cd (b k)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport hφc.mul_right
    rw [← integral_finsetSum _ fun k _ ↦ hint k]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Finset.mul_sum, laplacian_eq_sum_fderiv_basis b hu x]
  have htemp : ∀ z : E, (fun ξ : E ↦ (⟪ξ, z⟫_ℝ : ℂ)).HasTemperateGrowth := fun z ↦
    Complex.ofRealCLM.hasTemperateGrowth.comp ((innerSL ℝ).flip z).hasTemperateGrowth
  have hf_comm : ∀ m z : E,
      (fun ξ : E ↦ (⟪ξ, m⟫_ℝ : ℂ) * (𝓕 (dLp z)) ξ) =ᵐ[volume]
        fun ξ ↦ (⟪ξ, z⟫_ℝ : ℂ) * (𝓕 (dLp m)) ξ := by
    intro m z
    have hF := congrArg (𝓕 : 𝓢'(E, ℂ) → _) (hcomm_dist m z)
    rw [TemperedDistribution.fourier_lineDerivOp_eq, TemperedDistribution.fourier_lineDerivOp_eq,
      Lp.fourier_toTemperedDistribution_eq, Lp.fourier_toTemperedDistribution_eq] at hF
    have h1 : LocallyIntegrable (fun ξ : E ↦
        (2 * ↑Real.pi * Complex.I) * ((⟪ξ, m⟫_ℝ : ℂ) * (𝓕 (dLp z)) ξ)) volume :=
      LocallyIntegrable.continuous_mul continuous_const
        (LocallyIntegrable.continuous_mul
          (Complex.continuous_ofReal.comp ((innerSL ℝ).flip m).continuous)
          ((Lp.memLp (𝓕 (dLp z))).locallyIntegrable (by norm_num)))
    have h2 : LocallyIntegrable (fun ξ : E ↦
        (2 * ↑Real.pi * Complex.I) * ((⟪ξ, z⟫_ℝ : ℂ) * (𝓕 (dLp m)) ξ)) volume :=
      LocallyIntegrable.continuous_mul continuous_const
        (LocallyIntegrable.continuous_mul
          (Complex.continuous_ofReal.comp ((innerSL ℝ).flip z).continuous)
          ((Lp.memLp (𝓕 (dLp m))).locallyIntegrable (by norm_num)))
    have hae := ae_eq_of_integral_schwartz_eq h1 h2 fun φ ↦ ?_
    · filter_upwards [hae] with ξ hξ
      have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      exact mul_left_cancel₀ hpi hξ
    · have hev := congrArg (fun T : 𝓢'(E, ℂ) ↦ T φ) hF
      simp only [smul_apply, Lp.smulLeftCLM_toTemperedDistribution_apply (htemp m),
        Lp.smulLeftCLM_toTemperedDistribution_apply (htemp z), ← integral_smul] at hev
      have hrew : ∀ (q : E) (f : Lp ℂ 2 volume),
          ∫ ξ, φ ξ • ((2 * ↑Real.pi * Complex.I) * ((⟪ξ, q⟫_ℝ : ℂ) * f ξ)) =
            ∫ ξ, (2 * ↑Real.pi * Complex.I) • (φ ξ • ((⟪ξ, q⟫_ℝ : ℂ) • f ξ)) := fun q f ↦
        integral_congr_ae (Eventually.of_forall fun ξ ↦ by
          simp only [smul_eq_mul]
          ring)
      rw [hrew m (𝓕 (dLp z)), hrew z (𝓕 (dLp m)), hev]
  have hf_sum : (fun ξ : E ↦ ∑ k : Fin (finrank ℝ E),
      (2 * ↑Real.pi * Complex.I * (⟪ξ, b k⟫_ℝ : ℂ)) * (𝓕 (dLp (b k))) ξ) =ᵐ[volume]
      fun ξ ↦ (𝓕 ΔLp) ξ := by
    have hF := congrArg (𝓕 : 𝓢'(E, ℂ) → _) hsum_dist
    have hFsum : 𝓕 (∑ k : Fin (finrank ℝ E), ∂_{b k} (dLp (b k) : 𝓢'(E, ℂ))) =
        ∑ k : Fin (finrank ℝ E), 𝓕 (∂_{b k} (dLp (b k) : 𝓢'(E, ℂ))) := by
      ext φ; simp
    rw [hFsum] at hF
    simp_rw [TemperedDistribution.fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq]
      at hF
    have h1 : LocallyIntegrable (fun ξ : E ↦ ∑ k : Fin (finrank ℝ E),
        (2 * ↑Real.pi * Complex.I * (⟪ξ, b k⟫_ℝ : ℂ)) * (𝓕 (dLp (b k))) ξ) volume :=
      locallyIntegrable_finsetSum _ fun k _ ↦
        LocallyIntegrable.continuous_mul
          (continuous_const.mul
            (Complex.continuous_ofReal.comp ((innerSL ℝ).flip (b k)).continuous))
          ((Lp.memLp (𝓕 (dLp (b k)))).locallyIntegrable (by norm_num))
    have h2 : LocallyIntegrable (fun ξ : E ↦ (𝓕 ΔLp) ξ) volume :=
      (Lp.memLp (𝓕 ΔLp)).locallyIntegrable (by norm_num)
    refine ae_eq_of_integral_schwartz_eq h1 h2 fun φ ↦ ?_
    have hev := congrArg (fun T : 𝓢'(E, ℂ) ↦ T φ) hF
    rw [sum_apply, Lp.toTemperedDistribution_apply] at hev
    simp_rw [smul_apply, Lp.smulLeftCLM_toTemperedDistribution_apply (htemp _), ← integral_smul]
      at hev
    have hint_k : ∀ k : Fin (finrank ℝ E), Integrable (fun ξ ↦ (2 * ↑Real.pi * Complex.I) •
        (φ ξ • ((⟪ξ, b k⟫_ℝ : ℂ) • (𝓕 (dLp (b k))) ξ))) volume := fun k ↦ by
      let g : E → ℂ := fun ξ ↦ (⟪ξ, b k⟫_ℝ : ℂ)
      have hloc : Integrable (fun ξ ↦
          (SchwartzMap.smulLeftCLM ℂ g φ) ξ * (𝓕 (dLp (b k))) ξ) volume :=
        ((SchwartzMap.smulLeftCLM ℂ g φ).memLp 2 volume).integrable_mul (Lp.memLp (𝓕 (dLp (b k))))
      refine (hloc.smul (2 * ↑Real.pi * Complex.I)).congr (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only [Pi.smul_apply]
      rw [SchwartzMap.smulLeftCLM_apply (htemp (b k))]
      simp only [smul_eq_mul]
      ring
    rw [← hev, ← integral_finsetSum _ fun k _ ↦ hint_k k]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp only [smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hF_eq : 𝓕 (∂_{v} (dLp w : 𝓢'(E, ℂ))) =
      𝓕 ((hessianComplex v w ΔLp : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) := by
    rw [TemperedDistribution.fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq,
      Lp.fourier_toTemperedDistribution_eq, hessianComplex, Lp.fourier_fourierMultiplierCLM]
    ext φ
    rw [smul_apply, Lp.smulLeftCLM_toTemperedDistribution_apply (htemp v),
      Lp.toTemperedDistribution_apply, ← integral_smul]
    refine integral_congr_ae ?_
    have hcomm_all := eventually_all.mpr fun k : Fin (finrank ℝ E) ↦ hf_comm w (b k)
    filter_upwards [hcomm_all, hf_sum, TauCeti.coeFn_hessianSymbolLp v w,
      Lp.coeFn_lpSMul (r := 2) (TauCeti.hessianSymbolLp v w) (𝓕 ΔLp),
      Measure.ae_ne volume (0 : E)] with ξ hck hcs hsym hsmul hξ0
    rw [hsmul, Pi.smul_apply', hsym]
    simp only [smul_eq_mul]
    rw [mul_left_comm]
    congr 1
    have hnorm_ne : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ0)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hnorm_sq : ∑ k : Fin (finrank ℝ E), (⟪ξ, b k⟫_ℝ : ℂ) ^ 2 = (‖ξ‖ : ℂ) ^ 2 := by
      simp_rw [← Complex.ofReal_pow]
      rw [← Complex.ofReal_sum, sum_inner_basis_sq b ξ, Complex.ofReal_pow]
    have hmul := congrArg (fun z : ℂ ↦ (2 * ↑Real.pi * Complex.I * (⟪ξ, w⟫_ℝ : ℂ)) * z) hcs
    have hlhs_sum : (2 * ↑Real.pi * Complex.I * (⟪ξ, w⟫_ℝ : ℂ)) * ∑ k : Fin (finrank ℝ E),
        (2 * ↑Real.pi * Complex.I * (⟪ξ, b k⟫_ℝ : ℂ)) * (𝓕 (dLp (b k))) ξ =
        (-4 * (Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2) * (𝓕 (dLp w)) ξ := by
      rw [Finset.mul_sum]
      have h1 : ∑ k : Fin (finrank ℝ E), (2 * ↑Real.pi * Complex.I * (⟪ξ, w⟫_ℝ : ℂ)) *
            ((2 * ↑Real.pi * Complex.I * (⟪ξ, b k⟫_ℝ : ℂ)) * (𝓕 (dLp (b k))) ξ) =
          ∑ k : Fin (finrank ℝ E), 4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 * (⟪ξ, b k⟫_ℝ : ℂ) *
            ((⟪ξ, w⟫_ℝ : ℂ) * (𝓕 (dLp (b k))) ξ) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
      have h2 : ∑ k : Fin (finrank ℝ E), 4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 *
            (⟪ξ, b k⟫_ℝ : ℂ) * ((⟪ξ, w⟫_ℝ : ℂ) * (𝓕 (dLp (b k))) ξ) =
          ∑ k : Fin (finrank ℝ E), 4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 * (⟪ξ, b k⟫_ℝ : ℂ) *
            ((⟪ξ, b k⟫_ℝ : ℂ) * (𝓕 (dLp w)) ξ) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hck k]
      have h3 : ∑ k : Fin (finrank ℝ E), 4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 *
            (⟪ξ, b k⟫_ℝ : ℂ) * ((⟪ξ, b k⟫_ℝ : ℂ) * (𝓕 (dLp w)) ξ) =
          (4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 *
            ∑ k : Fin (finrank ℝ E), (⟪ξ, b k⟫_ℝ : ℂ) ^ 2) * (𝓕 (dLp w)) ξ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [h1, h2, h3, Complex.I_sq, hnorm_sq]
      ring
    rw [hlhs_sum] at hmul
    rw [TauCeti.hessianSymbol_apply]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow]
    have hmul2 := congrArg (fun z : ℂ ↦ (⟪ξ, v⟫_ℝ : ℂ) * z) hmul
    have hcoeff : (-4 * (Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi)) (pow_ne_zero 2 hnorm_ne)
    apply mul_left_cancel₀ hcoeff
    calc (-4 * (Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2) *
          (2 * ↑Real.pi * Complex.I * ((⟪ξ, v⟫_ℝ : ℂ) * (𝓕 (dLp w)) ξ))
        = (2 * ↑Real.pi * Complex.I) *
            ((⟪ξ, v⟫_ℝ : ℂ) * ((-4 * (Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2) * (𝓕 (dLp w)) ξ)) := by
          ring
      _ = (2 * ↑Real.pi * Complex.I) *
            ((⟪ξ, v⟫_ℝ : ℂ) * (2 * ↑Real.pi * Complex.I * (⟪ξ, w⟫_ℝ : ℂ) * (𝓕 ΔLp) ξ)) := by
          rw [hmul2]
      _ = (-4 * (Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2) *
            ((⟪ξ, v⟫_ℝ : ℂ) * (⟪ξ, w⟫_ℝ : ℂ) / (‖ξ‖ : ℂ) ^ 2 * (𝓕 ΔLp) ξ) := by
          field_simp [hnorm_ne]; rw [Complex.I_sq]; ring
  calc (∂_{v} (dLp w : 𝓢'(E, ℂ)))
      = 𝓕⁻ (𝓕 (∂_{v} (dLp w : 𝓢'(E, ℂ)))) := (fourierInv_fourier_eq _).symm
    _ = 𝓕⁻ (𝓕 ((hessianComplex v w ΔLp : Lp ℂ 2 volume) : 𝓢'(E, ℂ))) := by rw [hF_eq]
    _ = ((hessianComplex v w ΔLp : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) := fourierInv_fourier_eq _

private lemma secondDeriv_bridge_test_pairing [Nontrivial E] {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hdu2 : MemLp (fderiv ℝ u) 2 volume) (hΔ2 : MemLp (Δ u) 2 volume)
    (v w : E) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, ψ x • fderiv ℝ (fun y ↦ fderiv ℝ u y w) x v =
        ∫ x, ψ x • (hessianReal v w (hΔ2.toLp (Δ u)) : E → ℝ) x ∧
      ∫ x, ψ x • ((hessianComplex v w
          (Complex.ofRealCLM.compLpL 2 volume (hΔ2.toLp (Δ u))) : Lp ℂ 2 volume) x).im = 0 := by
  let d : E → ℝ := fun x ↦ fderiv ℝ u x w
  have hd_cd : ContDiff ℝ 1 d := (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hd2 : MemLp d 2 volume := (ContinuousLinearMap.apply ℝ ℝ w).comp_memLp' hdu2
  let dLp : Lp ℂ 2 (volume : Measure E) := Complex.ofRealCLM.compLpL 2 volume (hd2.toLp d)
  let ΔLp : Lp ℂ 2 (volume : Measure E) :=
    Complex.ofRealCLM.compLpL 2 volume (hΔ2.toLp (Δ u))
  have hbridge :
      ((∂_{v} (dLp : 𝓢'(E, ℂ))) : 𝓢'(E, ℂ)) =
        ((hessianComplex v w ΔLp : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) :=
    secondDeriv_distributional_fourier_bridge hu hdu2 hΔ2 v w hd2
  let hψs : 𝓢(E, ℝ) := hψc.toSchwartzMap hψ
  have hψs_eq : (hψs : E → ℝ) = ψ := funext (HasCompactSupport.toSchwartzMap_toFun hψc hψ)
  have hL : (∂_{v} (dLp : 𝓢'(E, ℂ))) (hψs.postcompCLM Complex.ofRealCLM) =
      ((∫ x, ψ x • fderiv ℝ d x v : ℝ) : ℂ) := by
    rw [TemperedDistribution.lineDerivOp_apply_apply, TauCeti.lineDerivOp_postcompCLM,
      map_neg, Lp.toTemperedDistribution_apply]
    have hint1 : Integrable (fun x ↦ lineDeriv ℝ ψ x v * d x) volume := by
      refine (((∂_{v} hψs).memLp 2).integrable_mul hd2).congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.mul_apply]
      rw [SchwartzMap.lineDerivOp_apply, hψs_eq]
    have heq_int : ∫ x, ((∂_{v} hψs).postcompCLM Complex.ofRealCLM) x • dLp x =
        ((∫ x, lineDeriv ℝ ψ x v * d x : ℝ) : ℂ) := by
      rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint1]
      refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL (hd2.toLp d), hd2.coeFn_toLp]
        with x hx1 hx2
      dsimp only [dLp]
      rw [SchwartzMap.postcompCLM_apply, SchwartzMap.lineDerivOp_apply, hψs_eq, hx1, hx2,
        Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, smul_eq_mul,
        Complex.ofReal_mul]
    rw [heq_int, ← Complex.ofReal_neg]
    have hibp := integral_schwartz_mul_lineDeriv_eq_neg hψs (by rwa [hψs_eq]) hd_cd v
    rw [hψs_eq] at hibp
    rw [hibp, neg_neg]
    simp only [smul_eq_mul]
  have hM_int : Integrable (fun x ↦ (hψs.postcompCLM Complex.ofRealCLM) x •
      (hessianComplex v w ΔLp) x) volume :=
    memLp_one_iff_integrable.1
      (((hψs.postcompCLM Complex.ofRealCLM).memLp 2).smul (Lp.memLp (hessianComplex v w ΔLp)))
  have hev := congrArg (fun T : 𝓢'(E, ℂ) ↦ T (hψs.postcompCLM Complex.ofRealCLM)) hbridge
  rw [hL, Lp.toTemperedDistribution_apply] at hev
  have hre_pt : ∀ (r : ℝ) (z : ℂ), Complex.reCLM ((r : ℂ) • z) = r • Complex.reCLM z :=
    fun r z ↦ by simp [Complex.mul_re]
  have him_pt : ∀ (r : ℝ) (z : ℂ), Complex.imCLM ((r : ℂ) • z) = r • z.im :=
    fun r z ↦ by simp [Complex.mul_im]
  constructor
  · have hre := congrArg Complex.re hev
    rw [Complex.ofReal_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hM_int]
      at hre
    refine hre.trans (integral_congr_ae ?_)
    filter_upwards [Complex.reCLM.coeFn_compLpL (hessianComplex v w ΔLp)] with x hx
    rw [hessianReal_eq_re_hessianComplex, hx, SchwartzMap.postcompCLM_apply,
      congrFun hψs_eq x, Complex.ofRealCLM_apply, hre_pt]
  · have him := congrArg Complex.im hev
    rw [Complex.ofReal_im, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hM_int] at him
    refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans him.symm
    rw [SchwartzMap.postcompCLM_apply, congrFun hψs_eq x, Complex.ofRealCLM_apply, him_pt]

/-- In `L²(E)`, directional second derivatives belong to `L²` and equal
`hessianReal v w (Δ u)`, without requiring `u ∈ L²(E)`. -/
theorem memLp_and_toLp_secondDeriv_eq_hessianReal_laplacian {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hdu2 : MemLp (fderiv ℝ u) 2 volume) (hΔ2 : MemLp (Δ u) 2 volume)
    (v w : E) :
    ∃ hmem : MemLp (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y w) x v) 2 volume,
      hmem.toLp _ = hessianReal v w (hΔ2.toLp (Δ u)) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hv0 : v = 0 := Subsingleton.elim v 0
    have hw0 : w = 0 := Subsingleton.elim w 0
    have hfun : (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y w) x v) = 0 := by
      ext x; simp [hv0]
    have hzero : hessianReal v w (hΔ2.toLp (Δ u)) = 0 := by
      rw [hv0, hw0, hessianReal_apply, hessianSymbolLp_zero]
      simp [map_zero]
    have hmem : MemLp (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y w) x v) 2 volume := by
      rw [hfun]; exact MemLp.zero
    refine ⟨hmem, Lp.ext ?_⟩
    rw [hzero]
    filter_upwards [hmem.coeFn_toLp, Lp.coeFn_zero ℝ 2 volume] with x hx1 hx2
    rw [hx1, hx2, congrFun hfun x, Pi.zero_apply]
  · set d := fun x ↦ fderiv ℝ u x w
    have hd_cd : ContDiff ℝ 1 d := (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hae : (fun x ↦ fderiv ℝ d x v) =ᵐ[volume]
        (hessianReal v w (hΔ2.toLp (Δ u)) : E → ℝ) := by
      have hloc1 : LocallyIntegrable (fun x ↦ fderiv ℝ d x v) volume :=
        ((hd_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).locallyIntegrable
      have hloc2 : LocallyIntegrable (hessianReal v w (hΔ2.toLp (Δ u)) : E → ℝ) volume :=
        (Lp.memLp _).locallyIntegrable (by norm_num)
      refine (ae_eq_zero_of_integral_contDiff_smul_eq_zero (hloc1.sub hloc2)
        fun ψ hψ hψc ↦ ?_).mono fun x hx ↦ sub_eq_zero.1 hx
      have hi1 := hloc1.integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
      have hi2 := hloc2.integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
      have hsub_eq : (fun x ↦ ψ x • ((fun y ↦ fderiv ℝ d y v) -
          (hessianReal v w (hΔ2.toLp (Δ u)) : E → ℝ)) x) =
          fun x ↦ ψ x • fderiv ℝ d x v - ψ x • (hessianReal v w (hΔ2.toLp (Δ u)) : E → ℝ) x :=
        funext fun x ↦ by simp only [Pi.sub_apply, smul_sub]
      rw [hsub_eq, integral_sub hi1 hi2, sub_eq_zero]
      exact (secondDeriv_bridge_test_pairing hu hdu2 hΔ2 v w hψ hψc).1
    have hmem : MemLp (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y w) x v) 2 volume :=
      (Lp.memLp (hessianReal v w (hΔ2.toLp (Δ u)))).ae_eq hae.symm
    refine ⟨hmem, Lp.ext (hmem.coeFn_toLp.trans hae)⟩

/-- Exact `L²` Hessian–Laplacian energy identity:
`∑ i j, ∫ x, (∂_{b_i} ∂_{b_j} u x)² = ∫ x, (Δ u x)²` for any finite orthonormal basis `b`,
with `u ∈ C²(E, ℝ)`, `∇u ∈ L²(E)`, and `Δ u ∈ L²(E)`. -/
theorem sum_integral_secondDeriv_sq_eq_integral_laplacian_sq
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hdu2 : MemLp (fderiv ℝ u) 2 volume) (hΔ2 : MemLp (Δ u) 2 volume) :
    ∑ i : ι, ∑ j : ι, ∫ x : E,
        (fderiv ℝ (fun y ↦ fderiv ℝ u y (b j)) x (b i)) ^ 2 =
      ∫ x : E, (Δ u x) ^ 2 := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have : IsEmpty ι := ⟨fun i ↦ by
      have h1 : ‖b i‖ = 1 := b.orthonormal.1 i
      have h0 : b i = 0 := Subsingleton.elim (b i) 0
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1⟩
    have hΔ0 : ∀ x : E, Δ u x = 0 := fun x ↦ by
      rw [laplacian_eq_sum_fderiv_basis b hu x]
      simp
    simp [hΔ0]
  · set ΔLp := Complex.ofRealCLM.compLpL 2 volume (hΔ2.toLp (Δ u))
    have him_zero : ∀ i j : ι,
        (fun x ↦ ((hessianComplex (b i) (b j) ΔLp : Lp ℂ 2 volume) x).im) =ᵐ[volume] 0 :=
      fun i j ↦ by
        have hloc : LocallyIntegrable
            (fun x ↦ ((hessianComplex (b i) (b j) ΔLp : Lp ℂ 2 volume) x).im) volume :=
          (Complex.imCLM.comp_memLp' (Lp.memLp _)).locallyIntegrable (by norm_num)
        exact ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun ψ hψ hψc ↦
          (secondDeriv_bridge_test_pairing hu hdu2 hΔ2 (b i) (b j) hψ hψc).2
    have hterm : ∀ i j : ι, ∫ x : E,
        (fderiv ℝ (fun y ↦ fderiv ℝ u y (b j)) x (b i)) ^ 2 =
        ∫ ξ : E, ((⟪ξ, b i⟫_ℝ * ⟪ξ, b j⟫_ℝ / ‖ξ‖ ^ 2) ^ 2) * ‖(𝓕 ΔLp) ξ‖ ^ 2 :=
      fun i j ↦ by
        obtain ⟨hmem, heq⟩ :=
          memLp_and_toLp_secondDeriv_eq_hessianReal_laplacian hu hdu2 hΔ2 (b i) (b j)
        have h1 : ∫ x, (fderiv ℝ (fun y ↦ fderiv ℝ u y (b j)) x (b i)) ^ 2 =
            ‖hessianReal (b i) (b j) (hΔ2.toLp (Δ u))‖ ^ 2 := by
          rw [← heq, ← Lp.integral_norm_sq_eq_norm_sq]
          refine integral_congr_ae ?_
          filter_upwards [hmem.coeFn_toLp] with x hx
          rw [hx, Real.norm_eq_abs, sq_abs]
        have h2 : ‖hessianReal (b i) (b j) (hΔ2.toLp (Δ u))‖ ^ 2 =
            ‖hessianComplex (b i) (b j) ΔLp‖ ^ 2 := by
          rw [← Lp.integral_norm_sq_eq_norm_sq (hessianReal (b i) (b j) (hΔ2.toLp (Δ u))),
            ← Lp.integral_norm_sq_eq_norm_sq (hessianComplex (b i) (b j) ΔLp)]
          refine integral_congr_ae ?_
          filter_upwards [Complex.reCLM.coeFn_compLpL (hessianComplex (b i) (b j) ΔLp),
            him_zero i j] with x hx him
          rw [hessianReal_eq_re_hessianComplex, hx, Complex.reCLM_apply, Real.norm_eq_abs, sq_abs,
            Complex.sq_norm, Complex.normSq_apply, him, Pi.zero_apply, mul_zero, add_zero, sq]
        rw [h1, h2, ← Lp.norm_fourier_eq (hessianComplex (b i) (b j) ΔLp),
          ← Lp.integral_norm_sq_eq_norm_sq (𝓕 (hessianComplex (b i) (b j) ΔLp))]
        refine integral_congr_ae ?_
        have hFM : 𝓕 (hessianComplex (b i) (b j) ΔLp) =
            TauCeti.hessianSymbolLp (b i) (b j) • 𝓕 ΔLp := Lp.fourier_fourierMultiplierCLM _ _
        filter_upwards [TauCeti.coeFn_hessianSymbolLp (b i) (b j),
          Lp.coeFn_lpSMul (r := 2) (TauCeti.hessianSymbolLp (b i) (b j)) (𝓕 ΔLp)]
          with ξ hsym hsmul
        rw [hFM, hsmul, Pi.smul_apply', hsym]
        simp only [smul_eq_mul, norm_mul, mul_pow]
        congr 1
        simp [TauCeti.hessianSymbol_apply, Complex.norm_real, div_pow, mul_pow]
    have hint : ∀ i j : ι, Integrable (fun ξ : E ↦
        ((⟪ξ, b i⟫_ℝ * ⟪ξ, b j⟫_ℝ / ‖ξ‖ ^ 2) ^ 2) * ‖(𝓕 ΔLp) ξ‖ ^ 2) := fun i j ↦
      integrable_hessian_symbol_sq_mul_norm_sq (𝓕 ΔLp) (b i) (b j)
        (b.orthonormal.1 i) (b.orthonormal.1 j)
    have hsum_j : ∀ i : ι, (∑ j : ι, ∫ ξ : E,
        ((⟪ξ, b i⟫_ℝ * ⟪ξ, b j⟫_ℝ / ‖ξ‖ ^ 2) ^ 2) * ‖(𝓕 ΔLp) ξ‖ ^ 2) =
        ∫ ξ : E, ∑ j : ι, ((⟪ξ, b i⟫_ℝ * ⟪ξ, b j⟫_ℝ / ‖ξ‖ ^ 2) ^ 2) * ‖(𝓕 ΔLp) ξ‖ ^ 2 :=
      fun i ↦ (integral_finsetSum _ fun j _ ↦ hint i j).symm
    calc ∑ i : ι, ∑ j : ι, ∫ x, (fderiv ℝ (fun y ↦ fderiv ℝ u y (b j)) x (b i)) ^ 2
        = ∑ i : ι, ∑ j : ι, ∫ ξ : E,
            ((⟪ξ, b i⟫_ℝ * ⟪ξ, b j⟫_ℝ / ‖ξ‖ ^ 2) ^ 2) * ‖(𝓕 ΔLp) ξ‖ ^ 2 := by
          simp_rw [hterm]
      _ = ∫ ξ : E, (∑ i : ι, ∑ j : ι,
            (⟪ξ, b i⟫_ℝ * ⟪ξ, b j⟫_ℝ / ‖ξ‖ ^ 2) ^ 2) * ‖(𝓕 ΔLp) ξ‖ ^ 2 := by
          simp_rw [hsum_j,
            ← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
          congr 1; ext ξ; simp only [Finset.sum_mul]
      _ = ∫ ξ : E, ‖(𝓕 ΔLp) ξ‖ ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [Measure.ae_ne volume (0 : E)] with ξ hξ0
          rw [sum_hessian_symbol_basis_sq_eq_one b (norm_ne_zero_iff.2 hξ0), one_mul]
      _ = ‖ΔLp‖ ^ 2 := by rw [Lp.integral_norm_sq_eq_norm_sq, Lp.norm_fourier_eq]
      _ = ‖hΔ2.toLp (Δ u)‖ ^ 2 := by
          rw [← Lp.integral_norm_sq_eq_norm_sq ΔLp,
            ← Lp.integral_norm_sq_eq_norm_sq (hΔ2.toLp (Δ u))]
          refine integral_congr_ae ?_
          filter_upwards [Complex.ofRealCLM.coeFn_compLpL (hΔ2.toLp (Δ u))] with x hx
          rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]
      _ = ∫ x : E, (Δ u x) ^ 2 := by
          rw [← Lp.integral_norm_sq_eq_norm_sq (hΔ2.toLp (Δ u))]
          refine integral_congr_ae ?_
          filter_upwards [hΔ2.coeFn_toLp] with x hx
          rw [hx, Real.norm_eq_abs, sq_abs]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma opNorm_clm_le_sum_basis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] G) :
    ‖L‖ ≤ ∑ i : ι, ‖L (b i)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv_eq : v = ∑ i : ι, ⟪v, b i⟫_ℝ • b i := by
    simpa only [real_inner_comm] using (b.sum_repr' v).symm
  conv_lhs => rw [hv_eq, map_sum]
  calc ‖∑ i : ι, L (⟪v, b i⟫_ℝ • b i)‖
      ≤ ∑ i : ι, ‖L (⟪v, b i⟫_ℝ • b i)‖ := norm_sum_le _ _
    _ = ∑ i : ι, |⟪v, b i⟫_ℝ| * ‖L (b i)‖ := by simp [map_smul, norm_smul]
    _ ≤ ∑ i : ι, ‖v‖ * ‖L (b i)‖ := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        simpa [b.orthonormal.1 i] using abs_real_inner_le_norm v (b i)
    _ = (∑ i : ι, ‖L (b i)‖) * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_fderiv_fderiv_le_sum_basis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {u : E → ℝ} (hu : ContDiff ℝ 2 u) (x : E) :
    ‖fderiv ℝ (fderiv ℝ u) x‖ ≤
      ∑ i : ι, ∑ j : ι, ‖fderiv ℝ (fun y ↦ fderiv ℝ u y (b j)) x (b i)‖ := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  refine (opNorm_clm_le_sum_basis b (fderiv ℝ (fderiv ℝ u) x)).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine (opNorm_clm_le_sum_basis b (fderiv ℝ (fderiv ℝ u) x (b i))).trans_eq ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [fderiv_clm_apply hd (differentiableAt_const _), (hasFDerivAt_const (b j) x).fderiv,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]

private lemma eLpNorm_fderiv_fderiv_le_sum {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : E → ℝ} (hu : ContDiff ℝ 2 u) {B : ℝ≥0∞}
    (hcomp : ∀ i j : Fin (finrank ℝ E),
      eLpNorm (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y (stdOrthonormalBasis ℝ E j)) x
        (stdOrthonormalBasis ℝ E i)) p volume ≤ B) :
    eLpNorm (fderiv ℝ (fderiv ℝ u)) p volume ≤ (((finrank ℝ E) ^ 2 : ℕ) : ℝ≥0∞) * B := by
  let b := stdOrthonormalBasis ℝ E
  have hD2_meas : AEStronglyMeasurable (fderiv ℝ (fderiv ℝ u)) volume :=
    ((hu.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).aestronglyMeasurable
  let F : Fin (finrank ℝ E) → Fin (finrank ℝ E) → E → ℝ := fun i j x ↦
    ‖fderiv ℝ (fun y ↦ fderiv ℝ u y (b j)) x (b i)‖
  calc eLpNorm (fderiv ℝ (fderiv ℝ u)) p volume
      ≤ eLpNorm (fun x ↦ ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E), F i j x) p volume :=
        eLpNorm_mono_ae_real (f := fderiv ℝ (fderiv ℝ u))
          (g := fun x ↦ ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E), F i j x) hD2_meas
          (Eventually.of_forall fun x ↦ norm_fderiv_fderiv_le_sum_basis b hu x)
    _ = eLpNorm (∑ i : Fin (finrank ℝ E),
          fun x ↦ ∑ j : Fin (finrank ℝ E), F i j x) p volume := by
        rw [Finset.sum_fn]
    _ ≤ ∑ i : Fin (finrank ℝ E), eLpNorm (fun x ↦ ∑ j : Fin (finrank ℝ E), F i j x) p volume :=
        eLpNorm_sum_le hp
    _ ≤ ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E), eLpNorm (F i j) p volume := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← Finset.sum_fn]; exact eLpNorm_sum_le hp
    _ ≤ ∑ _i : Fin (finrank ℝ E), ∑ _j : Fin (finrank ℝ E), B := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        dsimp only [F]
        have hmeas_ij : AEStronglyMeasurable
            (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y (b j)) x (b i)) volume :=
          ((((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous_fderiv
            one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
        rw [eLpNorm_norm _ hmeas_ij]; exact hcomp i j
    _ = (((finrank ℝ E) ^ 2 : ℕ) : ℝ≥0∞) * B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]
        push_cast; ring

/-- Calderón–Zygmund `Lᵖ` Hessian–Laplacian comparison for `1 < p < ∞`:
`‖∂_v ∂_w u‖_{Lᵖ} ≤ C_p ‖v‖ ‖w‖ ‖Δ u‖_{Lᵖ}` and `‖D² u‖_{Lᵖ} ≤ C_p ‖Δ u‖_{Lᵖ}`,
without requiring `u ∈ L²(E)`. -/
theorem exists_eLpNorm_secondDeriv_le_laplacian {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : E → ℝ}, ContDiff ℝ 2 u →
      MemLp (fderiv ℝ u) 2 volume → MemLp (Δ u) 2 volume → MemLp (Δ u) p volume →
      MemLp (fderiv ℝ (fderiv ℝ u)) p volume ∧
        (∀ v w : E, eLpNorm (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y w) x v) p volume ≤
          ENNReal.ofReal C * ‖v‖ₑ * ‖w‖ₑ * eLpNorm (Δ u) p volume) ∧
        eLpNorm (fderiv ℝ (fderiv ℝ u)) p volume ≤ ENNReal.ofReal C * eLpNorm (Δ u) p volume ∧
        (eLpNorm (fderiv ℝ (fderiv ℝ u)) p volume).toReal ≤
          C * (eLpNorm (Δ u) p volume).toReal := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_eLpNorm_hessianReal_le (E := E) hp hp_top
  set C : ℝ := ((finrank ℝ E : ℝ) ^ 2 + 1) * (C₀ : ℝ)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {u} hu hdu2 hΔ2 hΔp ↦ ?_⟩
  have hvw : ∀ v w : E,
      eLpNorm (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y w) x v) p volume ≤
        (C₀ : ℝ≥0∞) * ‖v‖₊ * ‖w‖₊ * eLpNorm (Δ u) p volume := fun v w ↦ by
    obtain ⟨hmem, heq⟩ := memLp_and_toLp_secondDeriv_eq_hessianReal_laplacian hu hdu2 hΔ2 v w
    have h1 : eLpNorm (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y w) x v) p volume =
        eLpNorm (hmem.toLp _) p volume := eLpNorm_congr_ae hmem.coeFn_toLp.symm
    have h2 : eLpNorm (hΔ2.toLp (Δ u)) p volume = eLpNorm (Δ u) p volume :=
      eLpNorm_congr_ae hΔ2.coeFn_toLp
    rw [h1, heq, ← h2]
    exact hC₀ v w (hΔ2.toLp (Δ u))
  have hvw' : ∀ v w : E,
      eLpNorm (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y w) x v) p volume ≤
        ENNReal.ofReal C * ‖v‖ₑ * ‖w‖ₑ * eLpNorm (Δ u) p volume := fun v w ↦ by
    refine (hvw v w).trans ?_
    have hC_le : (C₀ : ℝ≥0∞) ≤ ENNReal.ofReal C := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (by positivity) (by nlinarith))
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm]
    gcongr
  let b := stdOrthonormalBasis ℝ E
  have hcomp : ∀ i j : Fin (finrank ℝ E),
      eLpNorm (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y (b j)) x (b i)) p volume ≤
        (C₀ : ℝ≥0∞) * eLpNorm (Δ u) p volume := fun i j ↦ by
    have hi : (‖b i‖₊ : ℝ≥0∞) = 1 := by
      have h1 : ‖b i‖ = 1 := b.orthonormal.1 i
      exact_mod_cast show ‖b i‖₊ = 1 from NNReal.eq h1
    have hj : (‖b j‖₊ : ℝ≥0∞) = 1 := by
      have h1 : ‖b j‖ = 1 := b.orthonormal.1 j
      exact_mod_cast show ‖b j‖₊ = 1 from NNReal.eq h1
    simpa [hi, hj] using hvw (b i) (b j)
  have hle_sum : eLpNorm (fderiv ℝ (fderiv ℝ u)) p volume ≤
      ENNReal.ofReal C * eLpNorm (Δ u) p volume := by
    refine (eLpNorm_fderiv_fderiv_le_sum hp.le hu hcomp).trans ?_
    rw [← mul_assoc]
    have hle_const : (((finrank ℝ E) ^ 2 : ℕ) : ℝ≥0∞) * (C₀ : ℝ≥0∞) ≤ ENNReal.ofReal C := by
      have hle_real : ((finrank ℝ E : ℝ) ^ 2 : ℝ) * (C₀ : ℝ) ≤ C := by
        dsimp only [C]
        nlinarith [show (0 : ℝ) ≤ C₀ from C₀.coe_nonneg]
      calc (((finrank ℝ E) ^ 2 : ℕ) : ℝ≥0∞) * (C₀ : ℝ≥0∞)
          = ENNReal.ofReal (((finrank ℝ E : ℝ) ^ 2 : ℝ) * (C₀ : ℝ)) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
            congr 1
            simp
        _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hle_real
    gcongr
  have hfin : ENNReal.ofReal C * eLpNorm (Δ u) p volume ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΔp.eLpNorm_ne_top
  refine ⟨memLp_iff.2 (hle_sum.trans_lt hfin.lt_top), hvw', hle_sum, ?_⟩
  have hr := ENNReal.toReal_mono hfin hle_sum
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le] at hr

end HessianLaplacian

end PaperLib.Sobolev
