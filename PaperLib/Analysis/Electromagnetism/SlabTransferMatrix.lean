/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv

/-!
# Dielectric Slab and Zero-Thickness Surface Sheet Transfer Matrices

This module develops the unimodular $2 \times 2$ complex transfer matrix of a homogeneous
dielectric slab of thickness $L$ and electric susceptibility $\chi_{\mathrm{lay}}$, the
zero-thickness conductive/polarizable surface sheet transfer matrix of surface susceptibility
$\chi_s$, their group composition laws, and the zero-thickness thin-layer limit $L \to 0^+$ under
the scaling $\chi_{\mathrm{lay}} = \chi_s / L$, proved under standard Lean axioms.

## Main declarations

* `Electromagnetism.dielectricSlabMatrix`: $2 \times 2$ propagation transfer matrix of a
  homogeneous dielectric slab of wavenumber $k_0$, thickness $L$, and susceptibility
  $\chi_{\mathrm{lay}}$, with entrywise `@[simp, grind =]` API lemmas.
* `Electromagnetism.det_dielectricSlabMatrix`,
  `Electromagnetism.dielectricSlabMatrix_zero_thickness`,
  `Electromagnetism.dielectricSlabMatrix_add_thickness`,
  `Electromagnetism.dielectricSlabMatrix_mul_neg_thickness`: unimodularity, zero-thickness identity,
  thickness additivity, and inverse-thickness cancellation for `dielectricSlabMatrix`.
* `Electromagnetism.surfaceSheetMatrix`, `Electromagnetism.det_surfaceSheetMatrix`,
  `Electromagnetism.surfaceSheetMatrix_zero`, `Electromagnetism.surfaceSheetMatrix_mul`,
  `Electromagnetism.surfaceSheetMatrix_inv`, `Electromagnetism.surfaceSheetMatrix_one_one_ne_one`:
  $2 \times 2$ zero-thickness surface sheet transfer matrix, unimodularity, additive composition
  law in surface susceptibility, inverse identity, and concrete non-vacuity check.
* `Electromagnetism.tendsto_dielectricSlabMatrix_thinLayer`: entrywise convergence
  `dielectricSlabMatrix k₀ L (χs / L) → surfaceSheetMatrix k₀ χs` as `L → 0⁺`.
-/

public section

noncomputable section

namespace Electromagnetism

open Filter Set Topology

/-! ### Homogeneous Dielectric Slab Transfer Matrix -/

/-- Unimodular $2 \times 2$ transfer matrix of a homogeneous dielectric slab of thickness $L$,
wavenumber $k_0$, and electric susceptibility $\chi_{\mathrm{lay}}$ (with refractive index
$n_{\mathrm{lay}} = \sqrt{1 + \chi_{\mathrm{lay}}}$). -/
def dielectricSlabMatrix (k₀ L χLay : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let nLay := Complex.sqrt (1 + χLay)
  Matrix.of
    ![![Complex.cos (k₀ * nLay * L), -Complex.I / nLay * Complex.sin (k₀ * nLay * L)],
      ![-Complex.I * nLay * Complex.sin (k₀ * nLay * L), Complex.cos (k₀ * nLay * L)]]

/-- Definitional unfolding of `Electromagnetism.dielectricSlabMatrix`. -/
theorem dielectricSlabMatrix_def (k₀ L χLay : ℂ) :
    dielectricSlabMatrix k₀ L χLay =
      let nLay := Complex.sqrt (1 + χLay)
      Matrix.of
        ![![Complex.cos (k₀ * nLay * L), -Complex.I / nLay * Complex.sin (k₀ * nLay * L)],
          ![-Complex.I * nLay * Complex.sin (k₀ * nLay * L), Complex.cos (k₀ * nLay * L)]] := by
  rfl

@[simp, grind =]
theorem dielectricSlabMatrix_apply_zero_zero (k₀ L χLay : ℂ) :
    dielectricSlabMatrix k₀ L χLay 0 0 = Complex.cos (k₀ * Complex.sqrt (1 + χLay) * L) := by
  rfl

@[simp, grind =]
theorem dielectricSlabMatrix_apply_zero_one (k₀ L χLay : ℂ) :
    dielectricSlabMatrix k₀ L χLay 0 1 =
      -Complex.I / Complex.sqrt (1 + χLay) * Complex.sin (k₀ * Complex.sqrt (1 + χLay) * L) := by
  rfl

@[simp, grind =]
theorem dielectricSlabMatrix_apply_one_zero (k₀ L χLay : ℂ) :
    dielectricSlabMatrix k₀ L χLay 1 0 =
      -Complex.I * Complex.sqrt (1 + χLay) * Complex.sin (k₀ * Complex.sqrt (1 + χLay) * L) := by
  rfl

@[simp, grind =]
theorem dielectricSlabMatrix_apply_one_one (k₀ L χLay : ℂ) :
    dielectricSlabMatrix k₀ L χLay 1 1 = Complex.cos (k₀ * Complex.sqrt (1 + χLay) * L) := by
  rfl

private lemma complex_sq_sqrt (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  simp [Complex.sqrt]

private lemma complex_sqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ≠ 0 := by
  intro h0
  apply hz
  rw [← complex_sq_sqrt z, h0, sq, zero_mul]

private lemma neg_I_div_mul_neg_I_mul {n : ℂ} (hn : n ≠ 0) (s₁ s₂ : ℂ) :
    (-Complex.I / n * s₁) * (-Complex.I * n * s₂) = -(s₁ * s₂) := by
  calc (-Complex.I / n * s₁) * (-Complex.I * n * s₂)
      = (Complex.I * Complex.I) * (n / n) * (s₁ * s₂) := by ring
    _ = (-1) * 1 * (s₁ * s₂) := by rw [Complex.I_mul_I, div_self hn]
    _ = -(s₁ * s₂) := by ring

/-- Unimodularity of `Electromagnetism.dielectricSlabMatrix` when `1 + χLay ≠ 0`. -/
theorem det_dielectricSlabMatrix (k₀ L : ℂ) {χLay : ℂ} (hχ : 1 + χLay ≠ 0) :
    (dielectricSlabMatrix k₀ L χLay).det = 1 := by
  have hn : Complex.sqrt (1 + χLay) ≠ 0 := complex_sqrt_ne_zero hχ
  rw [Matrix.det_fin_two]
  simp only [dielectricSlabMatrix_apply_zero_zero, dielectricSlabMatrix_apply_zero_one,
    dielectricSlabMatrix_apply_one_zero, dielectricSlabMatrix_apply_one_one]
  rw [neg_I_div_mul_neg_I_mul hn, sub_neg_eq_add, ← sq, ← sq]
  exact Complex.cos_sq_add_sin_sq _

/-- Zero slab thickness yields the $2 \times 2$ identity transfer matrix. -/
@[simp]
theorem dielectricSlabMatrix_zero_thickness (k₀ χLay : ℂ) :
    dielectricSlabMatrix k₀ 0 χLay = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Slab thickness additivity: propagating across thicknesses $L_1$ and $L_2$ of a homogeneous
dielectric medium (`1 + χLay ≠ 0`) multiplies the slab transfer matrices. -/
theorem dielectricSlabMatrix_add_thickness (k₀ L₁ L₂ : ℂ) {χLay : ℂ} (hχ : 1 + χLay ≠ 0) :
    dielectricSlabMatrix k₀ (L₁ + L₂) χLay =
      dielectricSlabMatrix k₀ L₁ χLay * dielectricSlabMatrix k₀ L₂ χLay := by
  have hn : Complex.sqrt (1 + χLay) ≠ 0 := complex_sqrt_ne_zero hχ
  have harg :
      k₀ * Complex.sqrt (1 + χLay) * (L₁ + L₂) =
        k₀ * Complex.sqrt (1 + χLay) * L₁ + k₀ * Complex.sqrt (1 + χLay) * L₂ := by ring
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, dielectricSlabMatrix_apply_zero_zero, Matrix.mul_apply,
      Fin.sum_univ_two, dielectricSlabMatrix_apply_zero_one, dielectricSlabMatrix_apply_one_zero]
    rw [harg, Complex.cos_add, neg_I_div_mul_neg_I_mul hn]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, dielectricSlabMatrix_apply_zero_one,
      Matrix.mul_apply, Fin.sum_univ_two, dielectricSlabMatrix_apply_zero_zero,
      dielectricSlabMatrix_apply_one_one]
    rw [harg, Complex.sin_add]
    ring
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, dielectricSlabMatrix_apply_one_zero,
      Matrix.mul_apply, Fin.sum_univ_two, dielectricSlabMatrix_apply_one_one,
      dielectricSlabMatrix_apply_zero_zero]
    rw [harg, Complex.sin_add]
    ring
  · simp only [Fin.mk_one, Fin.isValue, dielectricSlabMatrix_apply_one_one, Matrix.mul_apply,
      Fin.sum_univ_two, dielectricSlabMatrix_apply_one_zero, dielectricSlabMatrix_apply_zero_one]
    rw [harg, Complex.cos_add, mul_comm (-Complex.I * Complex.sqrt (1 + χLay) * _) _,
      neg_I_div_mul_neg_I_mul hn]
    ring

/-- Negating the slab thickness inverts `Electromagnetism.dielectricSlabMatrix` when
`1 + χLay ≠ 0`. -/
theorem dielectricSlabMatrix_mul_neg_thickness (k₀ L : ℂ) {χLay : ℂ} (hχ : 1 + χLay ≠ 0) :
    dielectricSlabMatrix k₀ L χLay * dielectricSlabMatrix k₀ (-L) χLay = 1 := by
  rw [← dielectricSlabMatrix_add_thickness k₀ L (-L) hχ, add_neg_cancel,
    dielectricSlabMatrix_zero_thickness]

/-! ### Zero-Thickness Surface Sheet Transfer Matrix -/

/-- Zero-thickness conductive/polarizable surface sheet transfer matrix of surface susceptibility
$\chi_s$ at wavenumber $k_0$. -/
def surfaceSheetMatrix (k₀ χs : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 0], ![-Complex.I * k₀ * χs, 1]]

/-- Definitional unfolding of `Electromagnetism.surfaceSheetMatrix`. -/
theorem surfaceSheetMatrix_def (k₀ χs : ℂ) :
    surfaceSheetMatrix k₀ χs = Matrix.of ![![1, 0], ![-Complex.I * k₀ * χs, 1]] := by
  rfl

@[simp, grind =]
theorem surfaceSheetMatrix_apply_zero_zero (k₀ χs : ℂ) :
    surfaceSheetMatrix k₀ χs 0 0 = 1 := by
  rfl

@[simp, grind =]
theorem surfaceSheetMatrix_apply_zero_one (k₀ χs : ℂ) :
    surfaceSheetMatrix k₀ χs 0 1 = 0 := by
  rfl

@[simp, grind =]
theorem surfaceSheetMatrix_apply_one_zero (k₀ χs : ℂ) :
    surfaceSheetMatrix k₀ χs 1 0 = -Complex.I * k₀ * χs := by
  rfl

@[simp, grind =]
theorem surfaceSheetMatrix_apply_one_one (k₀ χs : ℂ) :
    surfaceSheetMatrix k₀ χs 1 1 = 1 := by
  rfl

/-- Unimodularity of `Electromagnetism.surfaceSheetMatrix`. -/
theorem det_surfaceSheetMatrix (k₀ χs : ℂ) :
    (surfaceSheetMatrix k₀ χs).det = 1 := by
  rw [Matrix.det_fin_two]
  simp

/-- Zero surface susceptibility yields the $2 \times 2$ identity transfer matrix. -/
@[simp]
theorem surfaceSheetMatrix_zero (k₀ : ℂ) :
    surfaceSheetMatrix k₀ 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Composition of stacked zero-thickness surface sheets adds surface susceptibilities. -/
theorem surfaceSheetMatrix_mul (k₀ χ₁ χ₂ : ℂ) :
    surfaceSheetMatrix k₀ χ₁ * surfaceSheetMatrix k₀ χ₂ = surfaceSheetMatrix k₀ (χ₁ + χ₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Negating the surface susceptibility inverts `Electromagnetism.surfaceSheetMatrix`. -/
theorem surfaceSheetMatrix_inv (k₀ χs : ℂ) :
    surfaceSheetMatrix k₀ χs * surfaceSheetMatrix k₀ (-χs) = 1 := by
  rw [surfaceSheetMatrix_mul, add_neg_cancel, surfaceSheetMatrix_zero]

/-- Non-vacuity check: at unit wavenumber and unit surface susceptibility,
`Electromagnetism.surfaceSheetMatrix` is distinct from the identity matrix. -/
theorem surfaceSheetMatrix_one_one_ne_one : surfaceSheetMatrix 1 1 ≠ 1 := by
  intro h
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) h
  simp [Complex.I_ne_zero] at h10

/-! ### Zero-Thickness Thin-Layer Asymptotic Limit -/

private lemma tendsto_sqrt_one_add_div_mul_nhdsGT_zero (χs : ℂ) :
    Tendsto (fun L : ℝ ↦ Complex.sqrt (1 + χs / (L : ℂ)) * (L : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hupper : Tendsto (fun L : ℝ ↦ Real.sqrt (L ^ 2 + ‖χs‖ * L)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun L : ℝ ↦ Real.sqrt (L ^ 2 + ‖χs‖ * L)) := by fun_prop
    have h0 : Tendsto (fun L : ℝ ↦ Real.sqrt (L ^ 2 + ‖χs‖ * L)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using hc.tendsto (0 : ℝ)
    exact h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun L ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with L (hL : 0 < L)
  have hsqrt_norm : ‖Complex.sqrt (1 + χs / (L : ℂ))‖ = Real.sqrt ‖1 + χs / (L : ℂ)‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← norm_pow, complex_sq_sqrt]
  have hnorm_le : ‖1 + χs / (L : ℂ)‖ ≤ 1 + ‖χs‖ / L := by
    calc ‖1 + χs / (L : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖χs / (L : ℂ)‖ := norm_add_le _ _
      _ = 1 + ‖χs‖ / L := by
          rw [norm_one, norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le]
  have halg : ‖1 + χs / (L : ℂ)‖ * L ^ 2 ≤ L ^ 2 + ‖χs‖ * L := by
    calc ‖1 + χs / (L : ℂ)‖ * L ^ 2 ≤ (1 + ‖χs‖ / L) * L ^ 2 :=
        mul_le_mul_of_nonneg_right hnorm_le (sq_nonneg L)
      _ = L ^ 2 + ‖χs‖ * L := by field_simp [hL.ne']
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le, hsqrt_norm]
  calc Real.sqrt ‖1 + χs / (L : ℂ)‖ * L
      = Real.sqrt ‖1 + χs / (L : ℂ)‖ * Real.sqrt (L ^ 2) := by rw [Real.sqrt_sq hL.le]
    _ = Real.sqrt (‖1 + χs / (L : ℂ)‖ * L ^ 2) :=
        (Real.sqrt_mul (norm_nonneg _) (L ^ 2)).symm
    _ ≤ Real.sqrt (L ^ 2 + ‖χs‖ * L) := Real.sqrt_le_sqrt halg

private lemma tendsto_complex_sinc_zero :
    Tendsto (fun w : ℂ ↦ if w = 0 then 1 else Complex.sin w / w) (𝓝 (0 : ℂ)) (𝓝 1) := by
  have hderiv : Tendsto (fun w : ℂ ↦ (w - 0)⁻¹ • (Complex.sin w - Complex.sin 0))
      (𝓝[≠] (0 : ℂ)) (𝓝 (Complex.cos 0)) :=
    (Complex.hasDerivAt_sin 0).tendsto_slope
  simp only [sub_zero, Complex.sin_zero, Complex.cos_zero, smul_eq_mul, mul_comm,
    ← div_eq_mul_inv] at hderiv
  rw [Metric.tendsto_nhdsWithin_nhds] at hderiv
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := hderiv ε hε
  refine ⟨δ, hδ, fun w hw ↦ ?_⟩
  by_cases hw0 : w = 0
  · simp [hw0, hε]
  · simp only [hw0, ↓reduceIte]
    exact hball hw0 hw

/-- Thin-layer transfer matrix limit: as $L \to 0^+$ along $(0, \infty)$,
`dielectricSlabMatrix k₀ (L : ℂ) (χs / (L : ℂ))` converges entrywise to
`surfaceSheetMatrix k₀ χs`. -/
theorem tendsto_dielectricSlabMatrix_thinLayer (k₀ χs : ℂ) :
    Tendsto (fun L : ℝ ↦ dielectricSlabMatrix k₀ (L : ℂ) (χs / (L : ℂ)))
      (𝓝[>] 0) (𝓝 (surfaceSheetMatrix k₀ χs)) := by
  let w : ℝ → ℂ := fun L ↦ k₀ * Complex.sqrt (1 + χs / (L : ℂ)) * (L : ℂ)
  have hw : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [w, mul_assoc] using
      (tendsto_sqrt_one_add_div_mul_nhdsGT_zero χs).const_mul k₀
  have hcos : Tendsto (fun L : ℝ ↦ Complex.cos (w L)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : Tendsto (fun L : ℝ ↦ Complex.cos (w L)) (𝓝[>] (0 : ℝ)) (𝓝 (Complex.cos 0)) :=
      (Complex.continuous_cos.tendsto 0).comp hw
    simpa using hc
  let sinc : ℂ → ℂ := fun z ↦ if z = 0 then 1 else Complex.sin z / z
  have hsinc : Tendsto (fun L : ℝ ↦ sinc (w L)) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    tendsto_complex_sinc_zero.comp hw
  have h10 : Tendsto (fun L : ℝ ↦ dielectricSlabMatrix k₀ (L : ℂ) (χs / (L : ℂ)) 1 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (-Complex.I * k₀ * χs)) := by
    have hlim : Tendsto (fun L : ℝ ↦ -Complex.I * k₀ * ((L : ℂ) + χs) * sinc (w L))
        (𝓝[>] (0 : ℝ)) (𝓝 (-Complex.I * k₀ * (0 + χs) * 1)) := by
      refine (((Complex.continuous_ofReal.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).add tendsto_const_nhds).const_mul (-Complex.I * k₀)).mul hsinc
    rw [zero_add, mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with L (hL : 0 < L)
    have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    simp only [dielectricSlabMatrix_apply_one_zero]
    set nLay := Complex.sqrt (1 + χs / (L : ℂ))
    have hsq : nLay ^ 2 * (L : ℂ) = (L : ℂ) + χs := by
      rw [complex_sq_sqrt]
      field_simp [hL_ne]
    by_cases hw0 : w L = 0
    · have hsin0 : Complex.sin (k₀ * nLay * (L : ℂ)) = 0 := by
        change Complex.sin (w L) = 0
        rw [hw0, Complex.sin_zero]
      have hkn0 : k₀ * nLay = 0 := mul_eq_zero.mp hw0 |>.resolve_right hL_ne
      have hzero_rhs : -Complex.I * k₀ * ((L : ℂ) + χs) * sinc (w L) = 0 := by
        rw [← hsq]
        rcases mul_eq_zero.mp hkn0 with rfl | hn0
        · simp
        · simp [hn0]
      rw [hsin0, mul_zero, hzero_rhs]
    · have hk_ne : k₀ ≠ 0 := fun hk0 ↦ hw0 (by simp [w, hk0])
      have hn_ne : nLay ≠ 0 := fun hn0 ↦ hw0 (by simp [w, nLay, hn0])
      simp only [sinc, hw0, ↓reduceIte, ← hsq]
      change -Complex.I * k₀ * (nLay ^ 2 * (L : ℂ)) *
          (Complex.sin (k₀ * nLay * (L : ℂ)) / (k₀ * nLay * (L : ℂ))) =
        -Complex.I * nLay * Complex.sin (k₀ * nLay * (L : ℂ))
      field_simp [hk_ne, hn_ne, hL_ne]
  have h01 : Tendsto (fun L : ℝ ↦ dielectricSlabMatrix k₀ (L : ℂ) (χs / (L : ℂ)) 0 1)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let g : ℝ → ℂ := fun L ↦
      if Complex.sqrt (1 + χs / (L : ℂ)) = 0 then 0 else sinc (w L)
    have hnorm : Tendsto (fun L : ℝ ↦ ‖sinc (w L)‖) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hn : Tendsto (fun L : ℝ ↦ ‖sinc (w L)‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖(1 : ℂ)‖) :=
        (continuous_norm.tendsto (1 : ℂ)).comp hsinc
      simpa using hn
    obtain ⟨b, hb⟩ := hnorm.isBoundedUnder_le
    let B : ℝ := max b 0
    have hB : 0 ≤ B := le_max_right b 0
    have hg_le : ∀ᶠ L in 𝓝[>] (0 : ℝ), ‖g L‖ ≤ B := by
      filter_upwards [eventually_map.mp hb] with L hLb
      dsimp only [g]
      split_ifs
      · simpa using hB
      · exact hLb.trans (le_max_left b 0)
    have hL0 : Tendsto (fun L : ℝ ↦ -Complex.I * k₀ * (L : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun L : ℝ ↦ -Complex.I * k₀ * (L : ℂ)) := by fun_prop
      have h0 : Tendsto (fun L : ℝ ↦ -Complex.I * k₀ * (L : ℂ)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using hc.tendsto (0 : ℝ)
      exact h0.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun L : ℝ ↦ (-Complex.I * k₀ * (L : ℂ)) * g L) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hupper : Tendsto (fun L : ℝ ↦ ‖-Complex.I * k₀ * (L : ℂ)‖ * B)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using hL0.norm.mul_const B
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (Eventually.of_forall fun L ↦ norm_nonneg _) ?_
      filter_upwards [hg_le] with L hLg
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hLg (norm_nonneg _)
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with L (hL : 0 < L)
    have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    simp only [dielectricSlabMatrix_apply_zero_one]
    set nLay := Complex.sqrt (1 + χs / (L : ℂ))
    dsimp only [g]
    split_ifs with hn0
    · simp [nLay, hn0]
    · by_cases hk0 : k₀ = 0
      · simp [w, hk0]
      · have hw0 : w L ≠ 0 := mul_ne_zero (mul_ne_zero hk0 hn0) hL_ne
        simp only [sinc, hw0, ↓reduceIte]
        change -Complex.I * k₀ * (L : ℂ) *
            (Complex.sin (k₀ * nLay * (L : ℂ)) / (k₀ * nLay * (L : ℂ))) =
          -Complex.I / nLay * Complex.sin (k₀ * nLay * (L : ℂ))
        field_simp [hk0, hn0, hL_ne]
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · simpa [w] using hcos
  · exact h01
  · exact h10
  · simpa [w] using hcos

end Electromagnetism
