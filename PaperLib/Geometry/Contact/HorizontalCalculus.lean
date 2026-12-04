/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Contact.UniformAtlas
import TauCeti.Geometry.Contact.Reeb
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Intrinsic Horizontal Calculus on Uniform Contact Darboux Atlases

This module develops the intrinsic horizontal and Reeb differential calculus (`dX1`, `dX2`,
`dReeb`, `dX11`, `dX12`, `dX21`, `dX22`, `delHor`, `dbarHor`, `horizDet`, `reebErr`) on a closed
contact three-manifold equipped with a `UniformContactAtlas`, together with uniform chart-transition
formulas and second-derivative bounds.

Note that `dX1`, `dX2`, `dX11`–`dX22`, `delHor`, and `dbarHor` depend on the chosen
`UniformContactAtlas` `U` (and its centered chart `U.chart y`), whereas `dReeb`
(`dReeb_eq_mfderiv_reebVectorField`, `dReeb_eq_symRDeriv`, and hence `reebErr`) and `horizDet`
(`horizDet_eq_chart`) are invariant under chart and atlas choice.

## Main definitions and results

* `PaperLib.Contact.dX1`, `PaperLib.Contact.dX2`, `PaperLib.Contact.dReeb`,
  `PaperLib.Contact.dX11`, `PaperLib.Contact.dX12`, `PaperLib.Contact.dX21`,
  `PaperLib.Contact.dX22`, `PaperLib.Contact.delHor`, `PaperLib.Contact.dbarHor`,
  `PaperLib.Contact.horizDet`, `PaperLib.Contact.reebErr`: horizontal and Reeb differential
  operators on smooth functions.
* `PaperLib.Contact.horizDet_eq_sq_sub_sq`: exact algebraic identity
  `horizDet U f y = ‖delHor U f y‖ ^ 2 - ‖dbarHor U f y‖ ^ 2`.
* `PaperLib.Contact.dReeb_eq_symRDeriv`, `PaperLib.Contact.dReeb_eq_mfderiv_reebVectorField`,
  `PaperLib.Contact.dX1_dX2_eq_chart`, `PaperLib.Contact.delHor_dbarHor_eq_chart`,
  `PaperLib.Contact.horizDet_eq_chart`, `PaperLib.Contact.dX1_dX2_reebErr_eq_chart`:
  chart-invariance and chart-transition formulas.
* `PaperLib.Contact.contMDiff_dReeb`, `PaperLib.Contact.contMDiff_reebErr`,
  `PaperLib.Contact.contMDiff_horizDet`, `PaperLib.Contact.dX1_dX2_horizDet`,
  `PaperLib.Contact.norm_dXij_le_of_chart`: smoothness, product rules, and uniform
  second-derivative transition bounds.

## References

* E. Giroux, *Géométrie de contact : de la dimension trois vers les dimensions supérieures*,
  Proceedings of the International Congress of Mathematicians (Beijing, 2002), Vol. II, Higher
  Education Press, 2002, pp. 405–414, Theorem 3.
* S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*, Journal of Differential
  Geometry **44** (1996), no. 4, 666–705.
* A. Ibort, D. Martínez Torres, and F. Presas, *On the construction of contact submanifolds with
  prescribed topology*, Journal of Differential Geometry **56** (2000), no. 2, 235–283.
-/

public section

open Function Set Topology Metric TauCeti
open scoped ContDiff Manifold Contact

namespace PaperLib.Contact

/-! ### 1. Intrinsic Horizontal Calculus on `UniformContactAtlas` -/

section HorizontalCalculus

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {α : SmoothForm 𝓘(ℝ, E) Y ℝ 1} (U : UniformContactAtlas α)

/-- First horizontal derivative in the symmetric Darboux model on `ℂ × ℝ`. -/
@[expose] noncomputable def symHor1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℂ × ℝ → F) (z : ℂ × ℝ) : F :=
  fderiv ℝ g z (symX z)

/-- Second horizontal derivative in the symmetric Darboux model on `ℂ × ℝ`. -/
@[expose] noncomputable def symHor2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℂ × ℝ → F) (z : ℂ × ℝ) : F :=
  fderiv ℝ g z (symY z)

/-- Reeb directional derivative in the symmetric Darboux model on `ℂ × ℝ`. -/
@[expose] noncomputable def symRDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℂ × ℝ → F) (z : ℂ × ℝ) : F :=
  fderiv ℝ g z symR

/-- Model holomorphic horizontal derivative `(1/2)(symHor1 g - i symHor2 g)`. -/
@[expose] noncomputable def symDel (g : ℂ × ℝ → ℂ) (z : ℂ × ℝ) : ℂ :=
  (1 / 2 : ℂ) * (symHor1 g z - Complex.I * symHor2 g z)

/-- Model antiholomorphic horizontal derivative `(1/2)(symHor1 g + i symHor2 g)`. -/
@[expose] noncomputable def symDbar (g : ℂ × ℝ → ℂ) (z : ℂ × ℝ) : ℂ :=
  (1 / 2 : ℂ) * (symHor1 g z + Complex.I * symHor2 g z)

/-- Model Reeb defect `∂_t g - i k g`. -/
@[expose] noncomputable def symReebErr (k : ℝ) (g : ℂ × ℝ → ℂ) (z : ℂ × ℝ) : ℂ :=
  symRDeriv g z - (Complex.I * (k : ℂ)) * g z

/-- First horizontal derivative `∂_{X₁} f (y)` in the normalized chart `U.chart y` at `0`. -/
@[expose] noncomputable def dX1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Y → F) (y : Y) : F :=
  fderiv ℝ (fun z ↦ f ((U.chart y).symm z)) 0 (1, 0)

/-- Second horizontal derivative `∂_{X₂} f (y)` in the normalized chart `U.chart y` at `0`. -/
@[expose] noncomputable def dX2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Y → F) (y : Y) : F :=
  fderiv ℝ (fun z ↦ f ((U.chart y).symm z)) 0 (Complex.I, 0)

/-- Reeb directional derivative `R_α(f)(y)` in the normalized chart `U.chart y` at `0`. -/
@[expose] noncomputable def dReeb {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Y → F) (y : Y) : F :=
  fderiv ℝ (fun z ↦ f ((U.chart y).symm z)) 0 (0, 1)

/-- Iterated horizontal second derivatives in the normalized chart `U.chart y` at `0`. -/
@[expose] noncomputable def dX11 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Y → F) (y : Y) : F :=
  symHor1 (symHor1 (fun z ↦ f ((U.chart y).symm z))) 0

/-- Mixed horizontal second derivative `X₁(X₂ f)(y)` in the normalized chart `U.chart y` at `0`. -/
@[expose] noncomputable def dX12 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Y → F) (y : Y) : F :=
  symHor1 (symHor2 (fun z ↦ f ((U.chart y).symm z))) 0

/-- Mixed horizontal second derivative `X₂(X₁ f)(y)` in the normalized chart `U.chart y` at `0`. -/
@[expose] noncomputable def dX21 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Y → F) (y : Y) : F :=
  symHor2 (symHor1 (fun z ↦ f ((U.chart y).symm z))) 0

/-- Iterated horizontal second derivative `X₂(X₂ f)(y)` in `U.chart y` at `0`. -/
@[expose] noncomputable def dX22 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Y → F) (y : Y) : F :=
  symHor2 (symHor2 (fun z ↦ f ((U.chart y).symm z))) 0

/-- Holomorphic horizontal derivative `∂_{hor} f (y) = (1/2)(∂_{X₁} f - i ∂_{X₂} f)`. -/
@[expose] noncomputable def delHor (f : Y → ℂ) (y : Y) : ℂ :=
  (1 / 2 : ℂ) * (dX1 U f y - Complex.I * dX2 U f y)

/-- Antiholomorphic horizontal derivative `∂̄_{hor} f (y) = (1/2)(∂_{X₁} f + i ∂_{X₂} f)`. -/
@[expose] noncomputable def dbarHor (f : Y → ℂ) (y : Y) : ℂ :=
  (1 / 2 : ℂ) * (dX1 U f y + Complex.I * dX2 U f y)

/-- Horizontal symplectic Jacobian `Δ_f(y) = cpxOmega (∂_{X₁} f) (∂_{X₂} f)`. -/
@[expose] noncomputable def horizDet (f : Y → ℂ) (y : Y) : ℝ :=
  cpxOmega (dX1 U f y) (dX2 U f y)

/-- Reeb asymptotic holomorphicity defect `E_R(f)(y) = R_α(f)(y) - i k f(y)`. -/
@[expose] noncomputable def reebErr (k : ℝ) (f : Y → ℂ) (y : Y) : ℂ :=
  dReeb U f y - (Complex.I * (k : ℂ)) * f y

theorem symHor1_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℂ × ℝ → F) (z : ℂ × ℝ) : symHor1 g z = fderiv ℝ g z (symX z) := rfl

theorem symHor2_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℂ × ℝ → F) (z : ℂ × ℝ) : symHor2 g z = fderiv ℝ g z (symY z) := rfl

theorem symRDeriv_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℂ × ℝ → F) (z : ℂ × ℝ) : symRDeriv g z = fderiv ℝ g z symR := rfl

theorem symDel_def (g : ℂ × ℝ → ℂ) (z : ℂ × ℝ) :
    symDel g z = (1 / 2 : ℂ) * (symHor1 g z - Complex.I * symHor2 g z) := rfl

theorem symDbar_def (g : ℂ × ℝ → ℂ) (z : ℂ × ℝ) :
    symDbar g z = (1 / 2 : ℂ) * (symHor1 g z + Complex.I * symHor2 g z) := rfl

theorem symReebErr_def (k : ℝ) (g : ℂ × ℝ → ℂ) (z : ℂ × ℝ) :
    symReebErr k g z = symRDeriv g z - (Complex.I * (k : ℂ)) * g z := rfl

theorem dX1_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Y → F) (y : Y) :
    dX1 U f y = fderiv ℝ (fun z ↦ f ((U.chart y).symm z)) 0 (1, 0) := rfl

theorem dX2_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Y → F) (y : Y) :
    dX2 U f y = fderiv ℝ (fun z ↦ f ((U.chart y).symm z)) 0 (Complex.I, 0) := rfl

theorem dReeb_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Y → F) (y : Y) :
    dReeb U f y = fderiv ℝ (fun z ↦ f ((U.chart y).symm z)) 0 (0, 1) := rfl

theorem dX11_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Y → F) (y : Y) :
    dX11 U f y = symHor1 (symHor1 (fun z ↦ f ((U.chart y).symm z))) 0 := rfl

theorem dX12_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Y → F) (y : Y) :
    dX12 U f y = symHor1 (symHor2 (fun z ↦ f ((U.chart y).symm z))) 0 := rfl

theorem dX21_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Y → F) (y : Y) :
    dX21 U f y = symHor2 (symHor1 (fun z ↦ f ((U.chart y).symm z))) 0 := rfl

theorem dX22_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Y → F) (y : Y) :
    dX22 U f y = symHor2 (symHor2 (fun z ↦ f ((U.chart y).symm z))) 0 := rfl

theorem delHor_def (f : Y → ℂ) (y : Y) :
    delHor U f y = (1 / 2 : ℂ) * (dX1 U f y - Complex.I * dX2 U f y) := rfl

theorem dbarHor_def (f : Y → ℂ) (y : Y) :
    dbarHor U f y = (1 / 2 : ℂ) * (dX1 U f y + Complex.I * dX2 U f y) := rfl

theorem horizDet_def (f : Y → ℂ) (y : Y) :
    horizDet U f y = cpxOmega (dX1 U f y) (dX2 U f y) := rfl

theorem reebErr_def (k : ℝ) (f : Y → ℂ) (y : Y) :
    reebErr U k f y = dReeb U f y - (Complex.I * (k : ℂ)) * f y := rfl

/-- Exact algebraic identity `cpxOmega v₁ v₂ = ‖(1/2)(v₁ - I v₂)‖² - ‖(1/2)(v₁ + I v₂)‖²`. -/
theorem cpxOmega_eq_sq_sub_sq (v₁ v₂ : ℂ) :
    cpxOmega v₁ v₂ =
      ‖(1 / 2 : ℂ) * (v₁ - Complex.I * v₂)‖ ^ 2 - ‖(1 / 2 : ℂ) * (v₁ + Complex.I * v₂)‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [cpxOmega_def, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
  ring

/-- Exact identity `horizDet U f y = ‖delHor U f y‖ ^ 2 - ‖dbarHor U f y‖ ^ 2`. -/
theorem horizDet_eq_sq_sub_sq (f : Y → ℂ) (y : Y) :
    horizDet U f y = ‖delHor U f y‖ ^ 2 - ‖dbarHor U f y‖ ^ 2 :=
  cpxOmega_eq_sq_sub_sq (dX1 U f y) (dX2 U f y)

/-- Smoothness of `symX : ℂ × ℝ → ℂ × ℝ`. -/
theorem contDiff_symX : ContDiff ℝ ∞ symX := by
  have hre : ContDiff ℝ ∞ (fun z : ℂ × ℝ ↦ (1 : ℂ)) := contDiff_const
  have him : ContDiff ℝ ∞ (fun z : ℂ × ℝ ↦ z.1.im / 2) :=
    (Complex.imCLM.contDiff.comp contDiff_fst).div_const 2
  exact hre.prodMk him

/-- Smoothness of `symY : ℂ × ℝ → ℂ × ℝ`. -/
theorem contDiff_symY : ContDiff ℝ ∞ symY := by
  have h1 : ContDiff ℝ ∞ (fun _ : ℂ × ℝ ↦ Complex.I) := contDiff_const
  have h2 : ContDiff ℝ ∞ (fun z : ℂ × ℝ ↦ -z.1.re / 2) :=
    (Complex.reCLM.contDiff.comp contDiff_fst).neg.div_const 2
  exact h1.prodMk h2

/-- Smoothness of `symHor1 g` at `z` when `g` is smooth at `z`. -/
theorem contDiffAt_symHor1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℂ × ℝ → F} {z : ℂ × ℝ} (hg : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (symHor1 g) z :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_symX.contDiffAt

/-- Smoothness of `symHor2 g` at `z` when `g` is smooth at `z`. -/
theorem contDiffAt_symHor2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℂ × ℝ → F} {z : ℂ × ℝ} (hg : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (symHor2 g) z :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_symY.contDiffAt

/-- Smoothness of `symRDeriv g` at `z` when `g` is smooth at `z`. -/
theorem contDiffAt_symRDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℂ × ℝ → F} {z : ℂ × ℝ} (hg : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (symRDeriv g) z :=
  (hg.fderiv_right (by simp)).clm_apply contDiffAt_const

/-- Smoothness of `z ↦ f ((U.chart y).symm z)` at `0` for smooth `f`. -/
theorem contDiffAt_chart_symm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Y → F} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (y : Y) :
    ContDiffAt ℝ ∞ (fun z ↦ f ((U.chart y).symm z)) 0 := by
  have h0 : (0 : ℂ × ℝ) ∈ (U.chart y).target :=
    U.closedBall_subset_target y (mem_closedBall_self U.r₀_pos.le)
  exact contMDiffAt_iff_contDiffAt.mp
    (hf.contMDiffAt.comp 0
      ((U.chart y).symm.contMDiffOn.contMDiffAt ((U.chart y).open_target.mem_nhds h0)))

/-- Differentiability of `z ↦ f ((U.chart y).symm z)` at `0` for smooth `f`. -/
theorem differentiableAt_chart_symm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Y → F} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (y : Y) :
    DifferentiableAt ℝ (fun z ↦ f ((U.chart y).symm z)) 0 :=
  (contDiffAt_chart_symm_comp U hf y).differentiableAt (by simp)

/-- Derivative of `z ↦ c * g z` as an `ℝ`-Fréchet derivative. -/
theorem fderiv_const_mul_apply {g : ℂ × ℝ → ℂ} {z : ℂ × ℝ} (hg : DifferentiableAt ℝ g z)
    (c : ℂ) (v : ℂ × ℝ) :
    fderiv ℝ (fun u ↦ c * g u) z v = c * fderiv ℝ g z v := by
  have hclm : HasFDerivAt (fun w : ℂ ↦ c * w) (ContinuousLinearMap.mul ℝ ℂ c) (g z) :=
    (ContinuousLinearMap.mul ℝ ℂ c).hasFDerivAt
  have hcomp := hclm.comp z hg.hasFDerivAt
  have hfd : fderiv ℝ (fun u ↦ c * g u) z = (ContinuousLinearMap.mul ℝ ℂ c).comp (fderiv ℝ g z) :=
    hcomp.fderiv
  rw [hfd]
  rfl

/-- Linearity of `symHor1` under `0`, `+`, and `c * ·`. -/
theorem symHor1_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (z : ℂ × ℝ) :
    symHor1 (fun _ : ℂ × ℝ ↦ (0 : F)) z = 0 := by simp [symHor1]

theorem symHor2_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (z : ℂ × ℝ) :
    symHor2 (fun _ : ℂ × ℝ ↦ (0 : F)) z = 0 := by simp [symHor2]

theorem symHor1_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g₁ g₂ : ℂ × ℝ → F} {z : ℂ × ℝ} (h₁ : DifferentiableAt ℝ g₁ z) (h₂ : DifferentiableAt ℝ g₂ z) :
    symHor1 (fun u ↦ g₁ u + g₂ u) z = symHor1 g₁ z + symHor1 g₂ z := by
  dsimp only [symHor1]; rw [fderiv_fun_add h₁ h₂]; rfl

theorem symHor2_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g₁ g₂ : ℂ × ℝ → F} {z : ℂ × ℝ} (h₁ : DifferentiableAt ℝ g₁ z) (h₂ : DifferentiableAt ℝ g₂ z) :
    symHor2 (fun u ↦ g₁ u + g₂ u) z = symHor2 g₁ z + symHor2 g₂ z := by
  dsimp only [symHor2]; rw [fderiv_fun_add h₁ h₂]; rfl

theorem symHor1_const_mul {g : ℂ × ℝ → ℂ} {z : ℂ × ℝ} (hg : DifferentiableAt ℝ g z) (c : ℂ) :
    symHor1 (fun u ↦ c * g u) z = c * symHor1 g z :=
  fderiv_const_mul_apply hg c (symX z)

theorem symHor2_const_mul {g : ℂ × ℝ → ℂ} {z : ℂ × ℝ} (hg : DifferentiableAt ℝ g z) (c : ℂ) :
    symHor2 (fun u ↦ c * g u) z = c * symHor2 g z :=
  fderiv_const_mul_apply hg c (symY z)

theorem symRDeriv_const_mul {g : ℂ × ℝ → ℂ} {z : ℂ × ℝ} (hg : DifferentiableAt ℝ g z) (c : ℂ) :
    symRDeriv (fun u ↦ c * g u) z = c * symRDeriv g z :=
  fderiv_const_mul_apply hg c symR

/-- Product rules for `symHor1`, `symHor2`, `symRDeriv` on `ℂ`-valued functions. -/
theorem symHor1_mul {g₁ g₂ : ℂ × ℝ → ℂ} {z : ℂ × ℝ}
    (h₁ : DifferentiableAt ℝ g₁ z) (h₂ : DifferentiableAt ℝ g₂ z) :
    symHor1 (fun u ↦ g₁ u * g₂ u) z = symHor1 g₁ z * g₂ z + g₁ z * symHor1 g₂ z := by
  dsimp only [symHor1]
  have h : fderiv ℝ (fun u ↦ g₁ u * g₂ u) z =
      g₁ z • fderiv ℝ g₂ z + g₂ z • fderiv ℝ g₁ z := (h₁.hasFDerivAt.mul h₂.hasFDerivAt).fderiv
  rw [h]; simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem symHor2_mul {g₁ g₂ : ℂ × ℝ → ℂ} {z : ℂ × ℝ}
    (h₁ : DifferentiableAt ℝ g₁ z) (h₂ : DifferentiableAt ℝ g₂ z) :
    symHor2 (fun u ↦ g₁ u * g₂ u) z = symHor2 g₁ z * g₂ z + g₁ z * symHor2 g₂ z := by
  dsimp only [symHor2]
  have h : fderiv ℝ (fun u ↦ g₁ u * g₂ u) z =
      g₁ z • fderiv ℝ g₂ z + g₂ z • fderiv ℝ g₁ z := (h₁.hasFDerivAt.mul h₂.hasFDerivAt).fderiv
  rw [h]; simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem symRDeriv_mul {g₁ g₂ : ℂ × ℝ → ℂ} {z : ℂ × ℝ}
    (h₁ : DifferentiableAt ℝ g₁ z) (h₂ : DifferentiableAt ℝ g₂ z) :
    symRDeriv (fun u ↦ g₁ u * g₂ u) z = symRDeriv g₁ z * g₂ z + g₁ z * symRDeriv g₂ z := by
  dsimp only [symRDeriv]
  have h : fderiv ℝ (fun u ↦ g₁ u * g₂ u) z =
      g₁ z • fderiv ℝ g₂ z + g₂ z • fderiv ℝ g₁ z := (h₁.hasFDerivAt.mul h₂.hasFDerivAt).fderiv
  rw [h]; simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem symDbar_mul {g₁ g₂ : ℂ × ℝ → ℂ} {z : ℂ × ℝ}
    (h₁ : DifferentiableAt ℝ g₁ z) (h₂ : DifferentiableAt ℝ g₂ z) :
    symDbar (fun u ↦ g₁ u * g₂ u) z = symDbar g₁ z * g₂ z + g₁ z * symDbar g₂ z := by
  dsimp only [symDbar]
  rw [symHor1_mul h₁ h₂, symHor2_mul h₁ h₂]
  ring

theorem symReebErr_mul (k : ℝ) {g₁ g₂ : ℂ × ℝ → ℂ} {z : ℂ × ℝ}
    (h₁ : DifferentiableAt ℝ g₁ z) (h₂ : DifferentiableAt ℝ g₂ z) :
    symReebErr k (fun u ↦ g₁ u * g₂ u) z =
      symRDeriv g₁ z * g₂ z + g₁ z * symReebErr k g₂ z := by
  dsimp only [symReebErr]
  rw [symRDeriv_mul h₁ h₂]
  ring

/-- Linearity of `dX1`, `dX2`, `dReeb`, `delHor`, `dbarHor`, `reebErr`, and `dXij`. -/
@[simp] theorem dX1_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (y : Y) :
    dX1 U (fun _ ↦ (0 : F)) y = 0 := by simp [dX1]

@[simp] theorem dX2_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (y : Y) :
    dX2 U (fun _ ↦ (0 : F)) y = 0 := by simp [dX2]

@[simp] theorem dReeb_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (y : Y) :
    dReeb U (fun _ ↦ (0 : F)) y = 0 := by simp [dReeb]

theorem dX1_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Y → F} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g) (y : Y) :
    dX1 U (fun x ↦ f x + g x) y = dX1 U f y + dX1 U g y := by
  dsimp only [dX1]
  rw [fderiv_fun_add (differentiableAt_chart_symm_comp U hf y)
    (differentiableAt_chart_symm_comp U hg y)]
  rfl

theorem dX2_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Y → F} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g) (y : Y) :
    dX2 U (fun x ↦ f x + g x) y = dX2 U f y + dX2 U g y := by
  dsimp only [dX2]
  rw [fderiv_fun_add (differentiableAt_chart_symm_comp U hf y)
    (differentiableAt_chart_symm_comp U hg y)]
  rfl

theorem dReeb_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Y → F} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g) (y : Y) :
    dReeb U (fun x ↦ f x + g x) y = dReeb U f y + dReeb U g y := by
  dsimp only [dReeb]
  rw [fderiv_fun_add (differentiableAt_chart_symm_comp U hf y)
    (differentiableAt_chart_symm_comp U hg y)]
  rfl

theorem dX1_const_mul (c : ℂ) {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) (y : Y) :
    dX1 U (fun x ↦ c * f x) y = c * dX1 U f y :=
  fderiv_const_mul_apply (differentiableAt_chart_symm_comp U hf y) c (1, 0)

theorem dX2_const_mul (c : ℂ) {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) (y : Y) :
    dX2 U (fun x ↦ c * f x) y = c * dX2 U f y :=
  fderiv_const_mul_apply (differentiableAt_chart_symm_comp U hf y) c (Complex.I, 0)

theorem dReeb_const_mul (c : ℂ) {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) (y : Y) :
    dReeb U (fun x ↦ c * f x) y = c * dReeb U f y :=
  fderiv_const_mul_apply (differentiableAt_chart_symm_comp U hf y) c (0, 1)

@[simp] theorem delHor_zero (y : Y) : delHor U (fun _ ↦ (0 : ℂ)) y = 0 := by
  simp [delHor]

@[simp] theorem dbarHor_zero (y : Y) : dbarHor U (fun _ ↦ (0 : ℂ)) y = 0 := by
  simp [dbarHor]

@[simp] theorem reebErr_zero (k : ℝ) (y : Y) : reebErr U k (fun _ ↦ (0 : ℂ)) y = 0 := by
  simp [reebErr]

theorem delHor_add {f g : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g) (y : Y) :
    delHor U (fun x ↦ f x + g x) y = delHor U f y + delHor U g y := by
  dsimp only [delHor]; rw [dX1_add U hf hg, dX2_add U hf hg]; ring

theorem dbarHor_add {f g : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g) (y : Y) :
    dbarHor U (fun x ↦ f x + g x) y = dbarHor U f y + dbarHor U g y := by
  dsimp only [dbarHor]; rw [dX1_add U hf hg, dX2_add U hf hg]; ring

theorem reebErr_add (k : ℝ) {f g : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g) (y : Y) :
    reebErr U k (fun x ↦ f x + g x) y = reebErr U k f y + reebErr U k g y := by
  dsimp only [reebErr]; rw [dReeb_add U hf hg]; ring

theorem delHor_const_mul (c : ℂ) {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) (y : Y) :
    delHor U (fun x ↦ c * f x) y = c * delHor U f y := by
  dsimp only [delHor]; rw [dX1_const_mul U c hf, dX2_const_mul U c hf]; ring

theorem dbarHor_const_mul (c : ℂ) {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) (y : Y) :
    dbarHor U (fun x ↦ c * f x) y = c * dbarHor U f y := by
  dsimp only [dbarHor]; rw [dX1_const_mul U c hf, dX2_const_mul U c hf]; ring

theorem reebErr_const_mul (k : ℝ) (c : ℂ) {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    (y : Y) : reebErr U k (fun x ↦ c * f x) y = c * reebErr U k f y := by
  dsimp only [reebErr]; rw [dReeb_const_mul U c hf]; ring

private theorem symHor1_eventuallyEq_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g₁ g₂ : ℂ × ℝ → F} (h₁ : ContDiffAt ℝ ∞ g₁ 0) (h₂ : ContDiffAt ℝ ∞ g₂ 0) :
    symHor1 (fun z ↦ g₁ z + g₂ z) =ᶠ[𝓝 0] fun z ↦ symHor1 g₁ z + symHor1 g₂ z := by
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ × ℝ), DifferentiableAt ℝ g₁ z :=
    ((h₁.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun _ h ↦ h.differentiableAt (by simp)
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ × ℝ), DifferentiableAt ℝ g₂ z :=
    ((h₂.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun _ h ↦ h.differentiableAt (by simp)
  filter_upwards [h1, h2] with z hz1 hz2
  exact symHor1_add hz1 hz2

private theorem symHor2_eventuallyEq_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g₁ g₂ : ℂ × ℝ → F} (h₁ : ContDiffAt ℝ ∞ g₁ 0) (h₂ : ContDiffAt ℝ ∞ g₂ 0) :
    symHor2 (fun z ↦ g₁ z + g₂ z) =ᶠ[𝓝 0] fun z ↦ symHor2 g₁ z + symHor2 g₂ z := by
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ × ℝ), DifferentiableAt ℝ g₁ z :=
    ((h₁.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun _ h ↦ h.differentiableAt (by simp)
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ × ℝ), DifferentiableAt ℝ g₂ z :=
    ((h₂.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun _ h ↦ h.differentiableAt (by simp)
  filter_upwards [h1, h2] with z hz1 hz2
  exact symHor2_add hz1 hz2

private theorem symHor1_eventuallyEq_const_mul (c : ℂ) {g : ℂ × ℝ → ℂ}
    (hg : ContDiffAt ℝ ∞ g 0) :
    symHor1 (fun z ↦ c * g z) =ᶠ[𝓝 0] fun z ↦ c * symHor1 g z := by
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ × ℝ), DifferentiableAt ℝ g z :=
    ((hg.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun _ h ↦ h.differentiableAt (by simp)
  filter_upwards [h1] with z hz
  exact symHor1_const_mul hz c

private theorem symHor2_eventuallyEq_const_mul (c : ℂ) {g : ℂ × ℝ → ℂ}
    (hg : ContDiffAt ℝ ∞ g 0) :
    symHor2 (fun z ↦ c * g z) =ᶠ[𝓝 0] fun z ↦ c * symHor2 g z := by
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ × ℝ), DifferentiableAt ℝ g z :=
    ((hg.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun _ h ↦ h.differentiableAt (by simp)
  filter_upwards [h1] with z hz
  exact symHor2_const_mul hz c

@[simp] theorem dX11_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (y : Y) :
    dX11 U (fun _ ↦ (0 : F)) y = 0 := by
  have h0 : symHor1 (fun _ : ℂ × ℝ ↦ (0 : F)) = fun _ ↦ 0 := funext symHor1_zero
  simp [dX11, h0, symHor1]

@[simp] theorem dX12_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (y : Y) :
    dX12 U (fun _ ↦ (0 : F)) y = 0 := by
  have h0 : symHor2 (fun _ : ℂ × ℝ ↦ (0 : F)) = fun _ ↦ 0 := funext symHor2_zero
  simp [dX12, h0, symHor1]

@[simp] theorem dX21_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (y : Y) :
    dX21 U (fun _ ↦ (0 : F)) y = 0 := by
  have h0 : symHor1 (fun _ : ℂ × ℝ ↦ (0 : F)) = fun _ ↦ 0 := funext symHor1_zero
  simp [dX21, h0, symHor2]

@[simp] theorem dX22_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (y : Y) :
    dX22 U (fun _ ↦ (0 : F)) y = 0 := by
  have h0 : symHor2 (fun _ : ℂ × ℝ ↦ (0 : F)) = fun _ ↦ 0 := funext symHor2_zero
  simp [dX22, h0, symHor2]

theorem dX11_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Y → F} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g) (y : Y) :
    dX11 U (fun x ↦ f x + g x) y = dX11 U f y + dX11 U g y := by
  have h1 := contDiffAt_chart_symm_comp U hf y
  have h2 := contDiffAt_chart_symm_comp U hg y
  dsimp only [dX11, symHor1]
  rw [(symHor1_eventuallyEq_add h1 h2).fderiv_eq]
  exact symHor1_add ((contDiffAt_symHor1 h1).differentiableAt (by simp))
    ((contDiffAt_symHor1 h2).differentiableAt (by simp))

theorem dX12_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Y → F} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g) (y : Y) :
    dX12 U (fun x ↦ f x + g x) y = dX12 U f y + dX12 U g y := by
  have h1 := contDiffAt_chart_symm_comp U hf y
  have h2 := contDiffAt_chart_symm_comp U hg y
  dsimp only [dX12, symHor1]
  rw [(symHor2_eventuallyEq_add h1 h2).fderiv_eq]
  exact symHor1_add ((contDiffAt_symHor2 h1).differentiableAt (by simp))
    ((contDiffAt_symHor2 h2).differentiableAt (by simp))

theorem dX21_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Y → F} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g) (y : Y) :
    dX21 U (fun x ↦ f x + g x) y = dX21 U f y + dX21 U g y := by
  have h1 := contDiffAt_chart_symm_comp U hf y
  have h2 := contDiffAt_chart_symm_comp U hg y
  dsimp only [dX21, symHor2]
  rw [(symHor1_eventuallyEq_add h1 h2).fderiv_eq]
  exact symHor2_add ((contDiffAt_symHor1 h1).differentiableAt (by simp))
    ((contDiffAt_symHor1 h2).differentiableAt (by simp))

theorem dX22_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Y → F} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g) (y : Y) :
    dX22 U (fun x ↦ f x + g x) y = dX22 U f y + dX22 U g y := by
  have h1 := contDiffAt_chart_symm_comp U hf y
  have h2 := contDiffAt_chart_symm_comp U hg y
  dsimp only [dX22, symHor2]
  rw [(symHor2_eventuallyEq_add h1 h2).fderiv_eq]
  exact symHor2_add ((contDiffAt_symHor2 h1).differentiableAt (by simp))
    ((contDiffAt_symHor2 h2).differentiableAt (by simp))

theorem dX11_const_mul (c : ℂ) {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) (y : Y) :
    dX11 U (fun x ↦ c * f x) y = c * dX11 U f y := by
  have h1 := contDiffAt_chart_symm_comp U hf y
  dsimp only [dX11, symHor1]
  rw [(symHor1_eventuallyEq_const_mul c h1).fderiv_eq]
  exact symHor1_const_mul ((contDiffAt_symHor1 h1).differentiableAt (by simp)) c

theorem dX12_const_mul (c : ℂ) {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) (y : Y) :
    dX12 U (fun x ↦ c * f x) y = c * dX12 U f y := by
  have h1 := contDiffAt_chart_symm_comp U hf y
  dsimp only [dX12, symHor1]
  rw [(symHor2_eventuallyEq_const_mul c h1).fderiv_eq]
  exact symHor1_const_mul ((contDiffAt_symHor2 h1).differentiableAt (by simp)) c

theorem dX21_const_mul (c : ℂ) {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) (y : Y) :
    dX21 U (fun x ↦ c * f x) y = c * dX21 U f y := by
  have h1 := contDiffAt_chart_symm_comp U hf y
  dsimp only [dX21, symHor2]
  rw [(symHor1_eventuallyEq_const_mul c h1).fderiv_eq]
  exact symHor2_const_mul ((contDiffAt_symHor1 h1).differentiableAt (by simp)) c

theorem dX22_const_mul (c : ℂ) {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) (y : Y) :
    dX22 U (fun x ↦ c * f x) y = c * dX22 U f y := by
  have h1 := contDiffAt_chart_symm_comp U hf y
  dsimp only [dX22, symHor2]
  rw [(symHor2_eventuallyEq_const_mul c h1).fderiv_eq]
  exact symHor2_const_mul ((contDiffAt_symHor2 h1).differentiableAt (by simp)) c

/-- Any vector in `ker (symDarbouxForm p)` equals `v.1.re • symX p + v.1.im • symY p`. -/
theorem eq_smul_symX_add_smul_symY_of_symDarbouxForm_zero {p v : ℂ × ℝ}
    (hv : symDarbouxForm.1 p ![v] = 0) :
    v = v.1.re • symX p + v.1.im • symY p := by
  rw [symDarbouxForm_apply] at hv
  ext
  · apply Complex.ext <;> simp [symX_def, symY_def]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, symX_def, symY_def, cpxOmega_def] at hv ⊢
    linarith

/-- On the open chart overlap between `U.chart p` and `U.chart q`, the transition map `ψ` pulls
back `symDarbouxForm` strictly. -/
theorem transition_symDarbouxForm_pullback (p q : Y) {z : ℂ × ℝ}
    (hz1 : z ∈ (U.chart p).target) (hz2 : (U.chart p).symm z ∈ (U.chart q).source) (v : ℂ × ℝ) :
    let ψ := fun u ↦ U.chart q ((U.chart p).symm u)
    symDarbouxForm.1 (ψ z) ![fderiv ℝ ψ z v] = symDarbouxForm.1 z ![v] := by
  intro ψ
  have hxs1 : (U.chart p).symm z ∈ (U.chart p).source := (U.chart p).map_target hz1
  have hmd1 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) (U.chart p).symm z :=
    (U.chart p).symm.mdifferentiableAt (by simp) hz1
  have hmd2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart q) ((U.chart p).symm z) :=
    (U.chart q).mdifferentiableAt (by simp) hz2
  have hfd : fderiv ℝ ψ z v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart q) ((U.chart p).symm z)
        (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) (U.chart p).symm z v) := by
    have h1 : mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ψ z v = fderiv ℝ ψ z v := by
      rw [mfderiv_eq_fderiv]; rfl
    rw [← h1]
    exact mfderiv_comp_apply z hmd2 hmd1 v
  rw [hfd, U.chart_pullback q ((U.chart p).symm z) hz2 _]
  have h1 := U.chart_pullback p ((U.chart p).symm z) hxs1
    (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) (U.chart p).symm z v)
  have hri : U.chart p ((U.chart p).symm z) = z := (U.chart p).toPartialEquiv.right_inv hz1
  rw [(U.chart p).mfderiv_apply_mfderiv_symm_apply (by simp) hz1 v, hri] at h1
  exact h1.symm

private lemma zero_mem_chart_target (y : Y) : (0 : ℂ × ℝ) ∈ (U.chart y).target :=
  U.closedBall_subset_target y (mem_closedBall_self U.r₀_pos.le)

private lemma chart_symm_zero (y : Y) : (U.chart y).symm 0 = y := by
  have h := (U.chart y).toPartialEquiv.left_inv (U.mem_source y)
  rwa [U.chart_self y] at h

/-- For `y ∈ (U.chart q).source`, the transition differential from `U.chart y` to `U.chart q` at
`0` fixes `symR = (0, 1)`. -/
theorem fderiv_transition_symR {y q : Y} (hy : y ∈ (U.chart q).source) :
    fderiv ℝ (fun z ↦ U.chart q ((U.chart y).symm z)) 0 symR = symR := by
  have hfst := transition_horiz_symR_fst_zero (U.chart_pullback y) (U.chart_pullback q)
    (U.mem_source y) hy
  rw [U.chart_self y] at hfst
  have h0t := zero_mem_chart_target U y
  have hli := chart_symm_zero U y
  have hpb := transition_symDarbouxForm_pullback U y q h0t (by rwa [hli]) symR
  dsimp only at hpb
  rw [symDarbouxForm_symR, symDarbouxForm_apply, hfst] at hpb
  ext
  · exact hfst
  · simpa [symR_def, cpxOmega_def] using hpb

/-- `dReeb U f y` computed in any chart `U.chart q` containing `y`. -/
theorem dReeb_eq_symRDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Y → F} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) {y q : Y} (hy : y ∈ (U.chart q).source) :
    dReeb U f y = symRDeriv (fun z ↦ f ((U.chart q).symm z)) (U.chart q y) := by
  let ψ := fun z ↦ U.chart q ((U.chart y).symm z)
  let g := fun z ↦ f ((U.chart q).symm z)
  have h0t := zero_mem_chart_target U y
  have hli := chart_symm_zero U y
  have hψ0 : ψ 0 = U.chart q y := by dsimp [ψ]; rw [hli]
  have hψ_at : DifferentiableAt ℝ ψ 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) ∞ (U.chart y).symm 0 :=
      (U.chart y).symm.contMDiffOn.contMDiffAt ((U.chart y).open_target.mem_nhds h0t)
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) ∞ (U.chart q) ((U.chart y).symm 0) := by
      rw [hli]; exact (U.chart q).contMDiffOn.contMDiffAt ((U.chart q).open_source.mem_nhds hy)
    exact (contMDiffAt_iff_contDiffAt.mp (h2.comp 0 h1)).differentiableAt (by simp)
  have hg_at : DifferentiableAt ℝ g (ψ 0) := by
    rw [hψ0]
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) ∞ (U.chart q).symm (U.chart q y) :=
      (U.chart q).symm.contMDiffOn.contMDiffAt
        ((U.chart q).open_target.mem_nhds ((U.chart q).map_source hy))
    exact (contMDiffAt_iff_contDiffAt.mp (hf.contMDiffAt.comp (U.chart q y) h1)).differentiableAt
      (by simp)
  have hev : (fun z ↦ f ((U.chart y).symm z)) =ᶠ[𝓝 0] g ∘ ψ := by
    have hopen : IsOpen ((U.chart y).target ∩ (U.chart y).symm ⁻¹' (U.chart q).source) :=
      (U.chart y).symm.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
        (U.chart y).open_target (U.chart q).open_source
    have hmem : (0 : ℂ × ℝ) ∈ (U.chart y).target ∩ (U.chart y).symm ⁻¹' (U.chart q).source :=
      ⟨h0t, by rwa [mem_preimage, hli]⟩
    filter_upwards [hopen.mem_nhds hmem] with z hz
    dsimp only [Function.comp, g, ψ]
    have hliq : (U.chart q).symm (U.chart q ((U.chart y).symm z)) = (U.chart y).symm z :=
      (U.chart q).toPartialEquiv.left_inv hz.2
    rw [hliq]
  dsimp only [dReeb, symRDeriv]
  rw [hev.fderiv_eq, fderiv_comp 0 hg_at hψ_at]
  change fderiv ℝ g (ψ 0) (fderiv ℝ ψ 0 symR) = fderiv ℝ g (U.chart q y) symR
  rw [hψ0, fderiv_transition_symR U hy]

/-- Smoothness of `dReeb U f` for any smooth `f : Y → F`. -/
theorem contMDiff_dReeb {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Y → F} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (dReeb U f) := by
  intro y
  let g := fun z ↦ f ((U.chart y).symm z)
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, F) ∞ (symRDeriv g) (U.chart y y) := by
    rw [U.chart_self y]
    exact contMDiffAt_iff_contDiffAt.mpr (contDiffAt_symRDeriv (contDiffAt_chart_symm_comp U hf y))
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) ∞ (U.chart y) y :=
    (U.chart y).contMDiffOn.contMDiffAt ((U.chart y).open_source.mem_nhds (U.mem_source y))
  have hev : dReeb U f =ᶠ[𝓝 y] fun x ↦ symRDeriv g (U.chart y x) := by
    filter_upwards [(U.chart y).open_source.mem_nhds (U.mem_source y)] with x hx
    exact dReeb_eq_symRDeriv U hf hx
  exact (h1.comp y h2).congr_of_eventuallyEq hev

/-- Smoothness of `reebErr U k f` for any smooth `f : Y → ℂ`. -/
theorem contMDiff_reebErr (k : ℝ) {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (reebErr U k f) :=
  (contMDiff_dReeb U hf).sub
    ((ContinuousLinearMap.mul ℝ ℂ (Complex.I * (k : ℂ))).contMDiff.comp hf)

/-- `dReeb U f y` coincides with the directional derivative along the intrinsic Reeb vector field
`α.reebVectorField y`. -/
theorem dReeb_eq_mfderiv_reebVectorField (hα : α.IsContactForm)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Y → F} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (y : Y) :
    dReeb U f y = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f y (α.reebVectorField y) := by
  have hinv := (U.chart y).isInvertible_mfderiv (by simp) (U.mem_source y)
  obtain ⟨v, hv⟩ := hinv.surjective (symR : TangentSpace 𝓘(ℝ, ℂ × ℝ) (U.chart y y))
  have hveq : v = α.reebVectorField y := by
    rw [hα.eq_reebVectorField_iff]
    constructor
    · rw [← U.chart_pullback y y (U.mem_source y) v, hv, U.chart_self y]
      exact symDarbouxForm_symR 0
    · intro w
      have hφ_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) 2 (U.chart y) y :=
        ((U.chart y).contMDiffOn.contMDiffAt
          ((U.chart y).open_source.mem_nhds (U.mem_source y))).of_le (by simp)
      have hα_at : ContMDiffAt 𝓘(ℝ, ℂ × ℝ)
          (𝓘(ℝ, ℂ × ℝ).prod 𝓘(ℝ, (ℂ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ)) 1
          (fun q ↦ Bundle.TotalSpace.mk' ((ℂ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) q (symDarbouxForm.1 q))
          (U.chart y y) :=
        (symDarbouxForm.contMDiff.of_le (by simp)).contMDiffAt
      have hnat := mpullback_mextDeriv_at (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℂ × ℝ)) hφ_at hα_at
      have hmext_eq : mextDeriv (TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart y)
          symDarbouxForm.1) y = mextDeriv α.1 y := by
        refine mextDeriv_congr_of_eventuallyEq ?_
        filter_upwards [(U.chart y).open_source.mem_nhds (U.mem_source y)] with x hx
        ext u
        obtain ⟨u', rfl⟩ : ∃ u' : TangentSpace 𝓘(ℝ, E) x, u = ![u'] :=
          ⟨u 0, funext fun i ↦ by fin_cases i; rfl⟩
        rw [TauCeti.mpullback_apply]
        have h1 : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart y) x
            ((![u'] : Fin 1 → TangentSpace 𝓘(ℝ, E) x) i)) =
            ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart y) x u'] := by
          funext i; fin_cases i; rfl
        rw [h1]
        exact U.chart_pullback y x hx u'
      have heval := congrArg (fun η ↦ η (![v, w] : Fin 2 → TangentSpace 𝓘(ℝ, E) y))
        (hmext_eq.symm.trans hnat.symm)
      rw [TauCeti.mpullback_apply] at heval
      let w' : ℂ × ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart y) y w
      have harg2 : (fun i : Fin 2 ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart y) y
          ((![v, w] : Fin 2 → TangentSpace 𝓘(ℝ, E) y) i)) = ![symR, w'] := by
        funext i; fin_cases i
        · exact hv
        · rfl
      rw [harg2] at heval
      have hev' : mextDeriv α.1 y ![v, w] = mextDeriv symDarbouxForm.1 (U.chart y y) ![symR, w'] :=
        heval
      rw [mextDeriv_symDarbouxForm_apply] at hev'
      simpa [symR_def, cpxOmega_def] using hev'
  have hevf : f =ᶠ[𝓝 y] (fun z ↦ f ((U.chart y).symm z)) ∘ (U.chart y) := by
    filter_upwards [(U.chart y).open_source.mem_nhds (U.mem_source y)] with x hx
    dsimp only [Function.comp]
    have hli : (U.chart y).symm (U.chart y x) = x := (U.chart y).toPartialEquiv.left_inv hx
    rw [hli]
  have hmd1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart y) y :=
    (U.chart y).mdifferentiableAt (by simp) (U.mem_source y)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, F)
      (fun z ↦ f ((U.chart y).symm z)) (U.chart y y) := by
    rw [U.chart_self y]
    exact mdifferentiableAt_iff_differentiableAt.mpr (differentiableAt_chart_symm_comp U hf y)
  have hmf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f y v =
      mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, F) (fun z ↦ f ((U.chart y).symm z)) (U.chart y y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart y) y v) := by
    rw [hevf.mfderiv_eq]
    exact mfderiv_comp_apply y hmd2 hmd1 v
  rw [← hveq, hmf, hv, U.chart_self y, mfderiv_eq_fderiv]
  rfl

/-- Transition formula for `dX1` and `dX2` in any chart `U.chart q` containing `y`. -/
theorem dX1_dX2_eq_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Y → F} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) {y q : Y} (hy : y ∈ (U.chart q).source) :
    let ψ := fun z ↦ U.chart q ((U.chart y).symm z)
    let g := fun z ↦ f ((U.chart q).symm z)
    let z₀ := U.chart q y
    dX1 U f y = (fderiv ℝ ψ 0 (1, 0)).1.re • symHor1 g z₀ +
        (fderiv ℝ ψ 0 (1, 0)).1.im • symHor2 g z₀ ∧
    dX2 U f y = (fderiv ℝ ψ 0 (Complex.I, 0)).1.re • symHor1 g z₀ +
        (fderiv ℝ ψ 0 (Complex.I, 0)).1.im • symHor2 g z₀ := by
  intro ψ g z₀
  have h0t := zero_mem_chart_target U y
  have hli := chart_symm_zero U y
  have hψ0 : ψ 0 = z₀ := by dsimp [ψ, z₀]; rw [hli]
  have hψ_at : DifferentiableAt ℝ ψ 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) ∞ (U.chart y).symm 0 :=
      (U.chart y).symm.contMDiffOn.contMDiffAt ((U.chart y).open_target.mem_nhds h0t)
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) ∞ (U.chart q) ((U.chart y).symm 0) := by
      rw [hli]; exact (U.chart q).contMDiffOn.contMDiffAt ((U.chart q).open_source.mem_nhds hy)
    exact (contMDiffAt_iff_contDiffAt.mp (h2.comp 0 h1)).differentiableAt (by simp)
  have hg_at : DifferentiableAt ℝ g (ψ 0) := by
    rw [hψ0]
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) ∞ (U.chart q).symm z₀ :=
      (U.chart q).symm.contMDiffOn.contMDiffAt
        ((U.chart q).open_target.mem_nhds ((U.chart q).map_source hy))
    exact (contMDiffAt_iff_contDiffAt.mp (hf.contMDiffAt.comp z₀ h1)).differentiableAt (by simp)
  have hev : (fun z ↦ f ((U.chart y).symm z)) =ᶠ[𝓝 0] g ∘ ψ := by
    have hopen : IsOpen ((U.chart y).target ∩ (U.chart y).symm ⁻¹' (U.chart q).source) :=
      (U.chart y).symm.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
        (U.chart y).open_target (U.chart q).open_source
    have hmem : (0 : ℂ × ℝ) ∈ (U.chart y).target ∩ (U.chart y).symm ⁻¹' (U.chart q).source :=
      ⟨h0t, by rwa [mem_preimage, hli]⟩
    filter_upwards [hopen.mem_nhds hmem] with z hz
    dsimp only [Function.comp, g, ψ]
    have hliq : (U.chart q).symm (U.chart q ((U.chart y).symm z)) = (U.chart y).symm z :=
      (U.chart q).toPartialEquiv.left_inv hz.2
    rw [hliq]
  have hker : ∀ w : ℂ, fderiv ℝ ψ 0 (w, 0) =
      (fderiv ℝ ψ 0 (w, 0)).1.re • symX z₀ + (fderiv ℝ ψ 0 (w, 0)).1.im • symY z₀ := by
    intro w
    have hpb := transition_symDarbouxForm_pullback U y q h0t (by rwa [hli]) (w, 0)
    have hzero : symDarbouxForm.1 0 ![(w, (0 : ℝ))] = 0 := by
      rw [symDarbouxForm_apply]; simp [cpxOmega_def]
    rw [hzero] at hpb
    change symDarbouxForm.1 (ψ 0) ![fderiv ℝ ψ 0 (w, 0)] = 0 at hpb
    rw [hψ0] at hpb
    exact eq_smul_symX_add_smul_symY_of_symDarbouxForm_zero hpb
  constructor
  · dsimp only [dX1, symHor1, symHor2]
    rw [hev.fderiv_eq, fderiv_comp 0 hg_at hψ_at]
    change fderiv ℝ g (ψ 0) (fderiv ℝ ψ 0 (1, 0)) = _
    rw [hψ0]
    conv_lhs => rw [hker 1]
    rw [map_add, map_smul, map_smul]
  · dsimp only [dX2, symHor1, symHor2]
    rw [hev.fderiv_eq, fderiv_comp 0 hg_at hψ_at]
    change fderiv ℝ g (ψ 0) (fderiv ℝ ψ 0 (Complex.I, 0)) = _
    rw [hψ0]
    conv_lhs => rw [hker Complex.I]
    rw [map_add, map_smul, map_smul]

/-- Complex-linear / antilinear transition identities for `delHor` and `dbarHor`. -/
theorem delHor_dbarHor_eq_chart {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    {y q : Y} (hy : y ∈ (U.chart q).source) :
    let A : ℂ →L[ℝ] ℂ :=
      (ContinuousLinearMap.fst ℝ ℂ ℝ).comp
        ((fderiv ℝ (fun z ↦ U.chart q ((U.chart y).symm z)) 0).comp
          (ContinuousLinearMap.inl ℝ ℂ ℝ))
    let αA : ℂ := (A 1 - Complex.I * A Complex.I) / 2
    let βA : ℂ := (A 1 + Complex.I * A Complex.I) / 2
    let g := fun z ↦ f ((U.chart q).symm z)
    let z₀ := U.chart q y
    delHor U f y = αA * symDel g z₀ + starRingEnd ℂ βA * symDbar g z₀ ∧
    dbarHor U f y = βA * symDel g z₀ + starRingEnd ℂ αA * symDbar g z₀ := by
  intro A αA βA g z₀
  obtain ⟨h1, h2⟩ := dX1_dX2_eq_chart U hf hy
  have hA1 : A 1 = (fderiv ℝ (fun z ↦ U.chart q ((U.chart y).symm z)) 0 (1, 0)).1 := rfl
  have hAI : A Complex.I =
      (fderiv ℝ (fun z ↦ U.chart q ((U.chart y).symm z)) 0 (Complex.I, 0)).1 := rfl
  have hcomb : ∀ (w v₁ v₂ : ℂ), w.re • v₁ + w.im • v₂ =
      w * ((1 / 2 : ℂ) * (v₁ - Complex.I * v₂)) +
        starRingEnd ℂ w * ((1 / 2 : ℂ) * (v₁ + Complex.I * v₂)) := fun w v₁ v₂ ↦ by
    apply Complex.ext <;> simp <;> ring
  have hd1 : dX1 U f y = A 1 * symDel g z₀ + starRingEnd ℂ (A 1) * symDbar g z₀ := by
    rw [h1, ← hA1]; exact hcomb (A 1) (symHor1 g z₀) (symHor2 g z₀)
  have hd2 : dX2 U f y = A Complex.I * symDel g z₀ +
      starRingEnd ℂ (A Complex.I) * symDbar g z₀ := by
    rw [h2, ← hAI]; exact hcomb (A Complex.I) (symHor1 g z₀) (symHor2 g z₀)
  constructor
  · dsimp only [delHor, αA, βA]
    rw [hd1, hd2]
    simp only [map_div₀, map_add, map_mul, Complex.conj_I, map_ofNat]
    ring
  · dsimp only [dbarHor, αA, βA]
    rw [hd1, hd2]
    simp only [map_div₀, map_sub, map_mul, Complex.conj_I, map_ofNat]
    ring

/-- Chart-invariance of the horizontal symplectic Jacobian `horizDet U f y`. -/
theorem horizDet_eq_chart {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    {y q : Y} (hy : y ∈ (U.chart q).source) :
    horizDet U f y =
      cpxOmega (symHor1 (fun z ↦ f ((U.chart q).symm z)) (U.chart q y))
        (symHor2 (fun z ↦ f ((U.chart q).symm z)) (U.chart q y)) := by
  obtain ⟨h1, h2⟩ := dX1_dX2_eq_chart U hf hy
  set ψ := fun z ↦ U.chart q ((U.chart y).symm z)
  have hdet : cpxOmega (fderiv ℝ ψ 0 (1, 0)).1 (fderiv ℝ ψ 0 (Complex.I, 0)).1 = 1 := by
    have h := transition_horiz_preserves_cpxOmega (U.chart_pullback y) (U.chart_pullback q)
      (U.mem_source y) hy (1, 0) (Complex.I, 0)
    rw [U.chart_self y] at h
    dsimp only [ψ]
    simpa [cpxOmega_def] using h
  dsimp only [horizDet]
  rw [h1, h2]
  set v₁ := symHor1 (fun z ↦ f ((U.chart q).symm z)) (U.chart q y)
  set v₂ := symHor2 (fun z ↦ f ((U.chart q).symm z)) (U.chart q y)
  set u₁ := (fderiv ℝ ψ 0 (1, 0)).1
  set u₂ := (fderiv ℝ ψ 0 (Complex.I, 0)).1
  have halg : cpxOmega (u₁.re • v₁ + u₁.im • v₂) (u₂.re • v₁ + u₂.im • v₂) =
      cpxOmega u₁ u₂ * cpxOmega v₁ v₂ := by
    simp only [cpxOmega_def, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    ring
  rw [halg, hdet, one_mul]

/-- Smoothness of `horizDet U f : Y → ℝ` for any smooth `f : Y → ℂ`. -/
theorem contMDiff_horizDet {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (horizDet U f) := by
  intro y
  let g := fun z ↦ f ((U.chart y).symm z)
  have hcd := contDiffAt_chart_symm_comp U hf y
  have h1 : ContDiffAt ℝ ∞ (symHor1 g) 0 := contDiffAt_symHor1 hcd
  have h2 : ContDiffAt ℝ ∞ (symHor2 g) 0 := contDiffAt_symHor2 hcd
  have hω : ContDiffAt ℝ ∞ (fun z ↦ cpxOmega (symHor1 g z) (symHor2 g z)) 0 := by
    dsimp only [cpxOmega_def]
    exact ((Complex.reCLM.contDiff.contDiffAt.comp 0 h1).mul
      (Complex.imCLM.contDiff.contDiffAt.comp 0 h2)).sub
      ((Complex.imCLM.contDiff.contDiffAt.comp 0 h1).mul
      (Complex.reCLM.contDiff.contDiffAt.comp 0 h2))
  have h1m : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun z ↦ cpxOmega (symHor1 g z) (symHor2 g z)) (U.chart y y) := by
    rw [U.chart_self y]
    exact contMDiffAt_iff_contDiffAt.mpr hω
  have h2m : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) ∞ (U.chart y) y :=
    (U.chart y).contMDiffOn.contMDiffAt ((U.chart y).open_source.mem_nhds (U.mem_source y))
  have hev : horizDet U f =ᶠ[𝓝 y] fun x ↦ cpxOmega (symHor1 g (U.chart y x))
      (symHor2 g (U.chart y x)) := by
    filter_upwards [(U.chart y).open_source.mem_nhds (U.mem_source y)] with x hx
    exact horizDet_eq_chart U hf hx
  exact (h1m.comp y h2m).congr_of_eventuallyEq hev

/-- Exact product formula for `dX1 U (horizDet U f) y` and `dX2 U (horizDet U f) y`. -/
theorem dX1_dX2_horizDet {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) (y : Y) :
    dX1 U (horizDet U f) y =
      cpxOmega (dX11 U f y) (dX2 U f y) + cpxOmega (dX1 U f y) (dX12 U f y) ∧
    dX2 U (horizDet U f) y =
      cpxOmega (dX21 U f y) (dX2 U f y) + cpxOmega (dX1 U f y) (dX22 U f y) := by
  let g := fun z ↦ f ((U.chart y).symm z)
  have h0t : (0 : ℂ × ℝ) ∈ (U.chart y).target :=
    U.closedBall_subset_target y (mem_closedBall_self U.r₀_pos.le)
  have hcd := contDiffAt_chart_symm_comp U hf y
  have h1d : DifferentiableAt ℝ (symHor1 g) 0 := (contDiffAt_symHor1 hcd).differentiableAt (by simp)
  have h2d : DifferentiableAt ℝ (symHor2 g) 0 := (contDiffAt_symHor2 hcd).differentiableAt (by simp)
  have hev : (fun z ↦ horizDet U f ((U.chart y).symm z)) =ᶠ[𝓝 0]
      fun z ↦ cpxOmega (symHor1 g z) (symHor2 g z) := by
    filter_upwards [(U.chart y).open_target.mem_nhds h0t] with z hz
    have hxs : (U.chart y).symm z ∈ (U.chart y).source := (U.chart y).map_target hz
    have hri : U.chart y ((U.chart y).symm z) = z := (U.chart y).toPartialEquiv.right_inv hz
    rw [horizDet_eq_chart U hf hxs, hri]
  have hd_cpxOmega : ∀ v : ℂ × ℝ,
      fderiv ℝ (fun z ↦ cpxOmega (symHor1 g z) (symHor2 g z)) 0 v =
        cpxOmega (fderiv ℝ (symHor1 g) 0 v) (symHor2 g 0) +
        cpxOmega (symHor1 g 0) (fderiv ℝ (symHor2 g) 0 v) := by
    intro v
    have hr1 : HasFDerivAt (fun z ↦ (symHor1 g z).re)
        (Complex.reCLM.comp (fderiv ℝ (symHor1 g) 0)) 0 :=
      Complex.reCLM.hasFDerivAt.comp 0 h1d.hasFDerivAt
    have hi1 : HasFDerivAt (fun z ↦ (symHor1 g z).im)
        (Complex.imCLM.comp (fderiv ℝ (symHor1 g) 0)) 0 :=
      Complex.imCLM.hasFDerivAt.comp 0 h1d.hasFDerivAt
    have hr2 : HasFDerivAt (fun z ↦ (symHor2 g z).re)
        (Complex.reCLM.comp (fderiv ℝ (symHor2 g) 0)) 0 :=
      Complex.reCLM.hasFDerivAt.comp 0 h2d.hasFDerivAt
    have hi2 : HasFDerivAt (fun z ↦ (symHor2 g z).im)
        (Complex.imCLM.comp (fderiv ℝ (symHor2 g) 0)) 0 :=
      Complex.imCLM.hasFDerivAt.comp 0 h2d.hasFDerivAt
    have hω : HasFDerivAt (fun z ↦ (symHor1 g z).re * (symHor2 g z).im -
        (symHor1 g z).im * (symHor2 g z).re)
        (((symHor1 g 0).re • (Complex.imCLM.comp (fderiv ℝ (symHor2 g) 0)) +
          (symHor2 g 0).im • (Complex.reCLM.comp (fderiv ℝ (symHor1 g) 0))) -
         ((symHor1 g 0).im • (Complex.reCLM.comp (fderiv ℝ (symHor2 g) 0)) +
          (symHor2 g 0).re • (Complex.imCLM.comp (fderiv ℝ (symHor1 g) 0)))) 0 :=
      (hr1.mul hi2).sub (hi1.mul hr2)
    change fderiv ℝ (fun z ↦ (symHor1 g z).re * (symHor2 g z).im -
      (symHor1 g z).im * (symHor2 g z).re) 0 v = _
    rw [hω.fderiv]
    simp only [sub_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      smul_eq_mul, cpxOmega_def]
    ring
  have hs10 : symHor1 g 0 = dX1 U f y := by simp [symHor1, dX1, symX_def, g]
  have hs20 : symHor2 g 0 = dX2 U f y := by simp [symHor2, dX2, symY_def, g]
  have h11 : fderiv ℝ (symHor1 g) 0 (1, 0) = dX11 U f y := by simp [dX11, symHor1, symX_def, g]
  have h12 : fderiv ℝ (symHor2 g) 0 (1, 0) = dX12 U f y := by simp [dX12, symHor1, symX_def, g]
  have h21 : fderiv ℝ (symHor1 g) 0 (Complex.I, 0) = dX21 U f y := by
    simp [dX21, symHor2, symY_def, g]
  have h22 : fderiv ℝ (symHor2 g) 0 (Complex.I, 0) = dX22 U f y := by
    simp [dX22, symHor2, symY_def, g]
  constructor
  · change fderiv ℝ (fun z ↦ horizDet U f ((U.chart y).symm z)) 0 (1, 0) = _
    rw [hev.fderiv_eq, hd_cpxOmega (1, 0), hs10, hs20, h11, h12]
  · change fderiv ℝ (fun z ↦ horizDet U f ((U.chart y).symm z)) 0 (Complex.I, 0) = _
    rw [hev.fderiv_eq, hd_cpxOmega (Complex.I, 0), hs10, hs20, h21, h22]

/-- Horizontal derivatives of `reebErr U k f` expressed in any chart `U.chart q` containing `y`. -/
theorem dX1_dX2_reebErr_eq_chart (k : ℝ) {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    {y q : Y} (hy : y ∈ (U.chart q).source) :
    let ψ := fun z ↦ U.chart q ((U.chart y).symm z)
    let g := fun z ↦ f ((U.chart q).symm z)
    let z₀ := U.chart q y
    dX1 U (reebErr U k f) y =
      (fderiv ℝ ψ 0 (1, 0)).1.re • symHor1 (symReebErr k g) z₀ +
      (fderiv ℝ ψ 0 (1, 0)).1.im • symHor2 (symReebErr k g) z₀ ∧
    dX2 U (reebErr U k f) y =
      (fderiv ℝ ψ 0 (Complex.I, 0)).1.re • symHor1 (symReebErr k g) z₀ +
      (fderiv ℝ ψ 0 (Complex.I, 0)).1.im • symHor2 (symReebErr k g) z₀ := by
  intro ψ g z₀
  obtain ⟨h1, h2⟩ := dX1_dX2_eq_chart U (contMDiff_reebErr U k hf) hy
  have hze : (fun z ↦ reebErr U k f ((U.chart q).symm z)) =ᶠ[𝓝 z₀] symReebErr k g := by
    filter_upwards [(U.chart q).open_target.mem_nhds ((U.chart q).map_source hy)] with z hz
    have hxs : (U.chart q).symm z ∈ (U.chart q).source := (U.chart q).map_target hz
    have hri : U.chart q ((U.chart q).symm z) = z := (U.chart q).toPartialEquiv.right_inv hz
    dsimp only [reebErr, symReebErr]
    rw [dReeb_eq_symRDeriv U hf hxs, hri]
  have hs1 : symHor1 (fun z ↦ reebErr U k f ((U.chart q).symm z)) z₀ =
      symHor1 (symReebErr k g) z₀ := by
    dsimp only [symHor1]; rw [hze.fderiv_eq]
  have hs2 : symHor2 (fun z ↦ reebErr U k f ((U.chart q).symm z)) z₀ =
      symHor2 (symReebErr k g) z₀ := by
    dsimp only [symHor2]; rw [hze.fderiv_eq]
  exact ⟨by rw [h1, hs1, hs2], by rw [h2, hs1, hs2]⟩

/-- Norm bound on `fderiv ℝ symX 0` and `fderiv ℝ symY 0`. -/
private theorem norm_fderiv_symX_le (v : ℂ × ℝ) : ‖fderiv ℝ symX 0 v‖ ≤ ‖v‖ := by
  have h1 : HasFDerivAt (fun _ : ℂ × ℝ ↦ (1 : ℂ)) (0 : (ℂ × ℝ) →L[ℝ] ℂ) 0 := hasFDerivAt_const _ _
  have h2 : HasFDerivAt (fun z : ℂ × ℝ ↦ z.1.im / 2)
      (((1 / 2 : ℝ) • Complex.imCLM).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) 0 := by
    have h := (((1 / 2 : ℝ) • Complex.imCLM).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt
      (x := (0 : ℂ × ℝ))
    convert h using 1
    funext u; simp [div_eq_inv_mul]
  change ‖fderiv ℝ (fun z : ℂ × ℝ ↦ ((1 : ℂ), z.1.im / 2)) 0 v‖ ≤ ‖v‖
  rw [(h1.prodMk h2).fderiv]
  have him : |v.1.im| ≤ ‖v.1‖ := Complex.abs_im_le_norm v.1
  have hfst : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have hle : 1 / 2 * |v.1.im| ≤ ‖v‖ := by linarith [abs_nonneg v.1.im]
  rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
  simp only [zero_apply, norm_zero, ContinuousLinearMap.comp_apply, FunLike.coe_smul,
    Pi.smul_apply, Complex.imCLM_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact max_le (norm_nonneg v) hle

private theorem norm_fderiv_symY_le (v : ℂ × ℝ) : ‖fderiv ℝ symY 0 v‖ ≤ ‖v‖ := by
  have h1 : HasFDerivAt (fun _ : ℂ × ℝ ↦ Complex.I) (0 : (ℂ × ℝ) →L[ℝ] ℂ) 0 := hasFDerivAt_const _ _
  have h2 : HasFDerivAt (fun z : ℂ × ℝ ↦ -z.1.re / 2)
      ((-(1 / 2 : ℝ) • Complex.reCLM).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) 0 := by
    have h := ((-(1 / 2 : ℝ) • Complex.reCLM).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt
      (x := (0 : ℂ × ℝ))
    convert h using 1
    funext u; simp [div_eq_inv_mul]
  change ‖fderiv ℝ (fun z : ℂ × ℝ ↦ (Complex.I, -z.1.re / 2)) 0 v‖ ≤ ‖v‖
  rw [(h1.prodMk h2).fderiv]
  have hre : |v.1.re| ≤ ‖v.1‖ := Complex.abs_re_le_norm v.1
  have hfst : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have hle : 1 / 2 * |v.1.re| ≤ ‖v‖ := by linarith [abs_nonneg v.1.re]
  rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
  simp only [zero_apply, norm_zero, ContinuousLinearMap.comp_apply, FunLike.coe_smul,
    Pi.smul_apply, Complex.reCLM_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
    Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact max_le (norm_nonneg v) hle

/-- Uniform chart-transition bound for the iterated horizontal second derivatives `dX11`, `dX12`,
`dX21`, `dX22` when `U.distY y q < U.δTr`. -/
theorem norm_dXij_le_of_chart {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    {y q : Y} (hyq : U.distY y q < U.δTr) {M₁ M₂h : ℝ} (hM₁ : 0 ≤ M₁)
    (h1 : ‖symHor1 (fun z ↦ f ((U.chart q).symm z)) (U.chart q y)‖ ≤ M₁)
    (h2 : ‖symHor2 (fun z ↦ f ((U.chart q).symm z)) (U.chart q y)‖ ≤ M₁)
    (h11 : ‖symHor1 (symHor1 (fun z ↦ f ((U.chart q).symm z))) (U.chart q y)‖ ≤ M₂h)
    (h12 : ‖symHor1 (symHor2 (fun z ↦ f ((U.chart q).symm z))) (U.chart q y)‖ ≤ M₂h)
    (h21 : ‖symHor2 (symHor1 (fun z ↦ f ((U.chart q).symm z))) (U.chart q y)‖ ≤ M₂h)
    (h22 : ‖symHor2 (symHor2 (fun z ↦ f ((U.chart q).symm z))) (U.chart q y)‖ ≤ M₂h) :
    ‖dX11 U f y‖ ≤ 2 * (U.M₂ + U.CTr) * M₁ + 4 * U.CTr ^ 2 * M₂h ∧
    ‖dX12 U f y‖ ≤ 2 * (U.M₂ + U.CTr) * M₁ + 4 * U.CTr ^ 2 * M₂h ∧
    ‖dX21 U f y‖ ≤ 2 * (U.M₂ + U.CTr) * M₁ + 4 * U.CTr ^ 2 * M₂h ∧
    ‖dX22 U f y‖ ≤ 2 * (U.M₂ + U.CTr) * M₁ + 4 * U.CTr ^ 2 * M₂h := by
  let ψ := fun z ↦ U.chart q ((U.chart y).symm z)
  let g := fun z ↦ f ((U.chart q).symm z)
  let z₀ := U.chart q y
  have h0t := zero_mem_chart_target U y
  have hli := chart_symm_zero U y
  have hy_q : y ∈ (U.chart q).source := by
    have h0 := (U.trans_mapsTo y q hyq 0 (mem_closedBall_self U.rTr_pos.le)).1
    rwa [hli] at h0
  have hψ0 : ψ 0 = z₀ := by dsimp [ψ, z₀]; rw [hli]
  have hψ_cd : ContDiffAt ℝ ∞ ψ 0 :=
    (U.trans_contDiffOn y q hyq).contDiffAt
      (Metric.isOpen_ball.mem_nhds (mem_ball_self U.rTr_pos))
  have hg_cd : ContDiffAt ℝ ∞ g z₀ := by
    have h1' : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) ∞ (U.chart q).symm z₀ :=
      (U.chart q).symm.contMDiffOn.contMDiffAt
        ((U.chart q).open_target.mem_nhds ((U.chart q).map_source hy_q))
    exact contMDiffAt_iff_contDiffAt.mp (hf.contMDiffAt.comp z₀ h1')
  have hDψ0 : ‖fderiv ℝ ψ 0‖ ≤ U.CTr :=
    U.trans_fderiv_le y q hyq 0 (mem_ball_self U.rTr_pos)
  have hD2ψ0 : ‖fderiv ℝ (fderiv ℝ ψ) 0‖ ≤ U.M₂ :=
    U.trans_fderiv2_le y q hyq 0 (mem_ball_self U.rTr_pos)
  have hstep : ∀ (X Y_vec : ℂ × ℝ → ℂ × ℝ),
      ContDiff ℝ ∞ X →
      (∀ z, symDarbouxForm.1 z ![X z] = 0) →
      ‖X 0‖ ≤ 1 →
      (∀ v, ‖fderiv ℝ X 0 v‖ ≤ ‖v‖) →
      (Y_vec 0 = (1, 0) ∨ Y_vec 0 = (Complex.I, 0)) →
      ‖fderiv ℝ (fun z ↦ fderiv ℝ (fun u ↦ f ((U.chart y).symm u)) z (X z)) 0 (Y_vec 0)‖ ≤
        2 * (U.M₂ + U.CTr) * M₁ + 4 * U.CTr ^ 2 * M₂h := by
    intro X Y_vec hX_cd hX_ker hX0 hDX hY0
    have hY0_norm : ‖Y_vec 0‖ ≤ 1 := by
      rcases hY0 with h | h <;> simp [h, Prod.norm_def]
    have hY0_ker : symDarbouxForm.1 0 ![Y_vec 0] = 0 := by
      rcases hY0 with h | h <;> rw [h, symDarbouxForm_apply] <;> simp [cpxOmega_def]
    -- On a neighborhood of `0`, express `fderiv (f ∘ chart_y⁻¹) z (X z)` via `g` and `ψ`.
    let a := fun z ↦ (fderiv ℝ ψ z (X z)).1.re
    let b := fun z ↦ (fderiv ℝ ψ z (X z)).1.im
    have hev : (fun z ↦ fderiv ℝ (fun u ↦ f ((U.chart y).symm u)) z (X z)) =ᶠ[𝓝 0]
        fun z ↦ (a z : ℂ) * symHor1 g (ψ z) + (b z : ℂ) * symHor2 g (ψ z) := by
      have hV_open : IsOpen (Metric.ball (0 : ℂ × ℝ) U.rTr) := Metric.isOpen_ball
      filter_upwards [hV_open.mem_nhds (mem_ball_self U.rTr_pos)] with z hz
      have hzt : z ∈ (U.chart y).target := U.closedBall_subset_target y
        (mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hz).le.trans
          (U.rTr_le.trans (by linarith [U.r₀_pos]))))
      have hzq : (U.chart y).symm z ∈ (U.chart q).source :=
        (U.trans_mapsTo y q hyq z (Metric.ball_subset_closedBall hz)).1
      have hψ_at : DifferentiableAt ℝ ψ z :=
        ((U.trans_contDiffOn y q hyq).contDiffAt (hV_open.mem_nhds hz)).differentiableAt (by simp)
      have hg_at : DifferentiableAt ℝ g (ψ z) := by
        have h1' : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) ∞ (U.chart q).symm (ψ z) :=
          (U.chart q).symm.contMDiffOn.contMDiffAt
            ((U.chart q).open_target.mem_nhds ((U.chart q).map_source hzq))
        exact (contMDiffAt_iff_contDiffAt.mp (hf.contMDiffAt.comp (ψ z) h1')).differentiableAt
          (by simp)
      have hev_z : (fun u ↦ f ((U.chart y).symm u)) =ᶠ[𝓝 z] g ∘ ψ := by
        filter_upwards [hV_open.mem_nhds hz] with u hu
        dsimp only [Function.comp, g, ψ]
        have hliu : (U.chart q).symm (U.chart q ((U.chart y).symm u)) = (U.chart y).symm u :=
          (U.chart q).toPartialEquiv.left_inv
            (U.trans_mapsTo y q hyq u (Metric.ball_subset_closedBall hu)).1
        rw [hliu]
      rw [hev_z.fderiv_eq, fderiv_comp z hg_at hψ_at]
      have hpb := transition_symDarbouxForm_pullback U y q hzt hzq (X z)
      rw [hX_ker z] at hpb
      dsimp only at hpb
      have hsplit := eq_smul_symX_add_smul_symY_of_symDarbouxForm_zero hpb
      change fderiv ℝ g (ψ z) (fderiv ℝ ψ z (X z)) = _
      rw [show fderiv ℝ ψ z (X z) = _ from hsplit, map_add, map_smul, map_smul]
      simp only [Complex.real_smul, symHor1, symHor2, a, b]; rfl
    rw [hev.fderiv_eq]
    have hV_cd : ContDiffAt ℝ ∞ (fun z ↦ fderiv ℝ ψ z (X z)) 0 :=
      (hψ_cd.fderiv_right (by simp)).clm_apply hX_cd.contDiffAt
    have ha_cd : ContDiffAt ℝ ∞ a 0 :=
      Complex.reCLM.contDiff.contDiffAt.comp 0
        ((ContinuousLinearMap.fst ℝ ℂ ℝ).contDiff.contDiffAt.comp 0 hV_cd)
    have hb_cd : ContDiffAt ℝ ∞ b 0 :=
      Complex.imCLM.contDiff.contDiffAt.comp 0
        ((ContinuousLinearMap.fst ℝ ℂ ℝ).contDiff.contDiffAt.comp 0 hV_cd)
    have hs1_cd : ContDiffAt ℝ ∞ (fun z ↦ symHor1 g (ψ z)) 0 :=
      (by rw [hψ0]; exact contDiffAt_symHor1 hg_cd : ContDiffAt ℝ ∞ (symHor1 g) (ψ 0)).comp 0 hψ_cd
    have hs2_cd : ContDiffAt ℝ ∞ (fun z ↦ symHor2 g (ψ z)) 0 :=
      (by rw [hψ0]; exact contDiffAt_symHor2 hg_cd : ContDiffAt ℝ ∞ (symHor2 g) (ψ 0)).comp 0 hψ_cd
    have ha_c : DifferentiableAt ℝ (fun z ↦ (a z : ℂ)) 0 :=
      Complex.ofRealCLM.differentiableAt.comp 0 (ha_cd.differentiableAt (by simp))
    have hb_c : DifferentiableAt ℝ (fun z ↦ (b z : ℂ)) 0 :=
      Complex.ofRealCLM.differentiableAt.comp 0 (hb_cd.differentiableAt (by simp))
    have hs1_d : DifferentiableAt ℝ (fun z ↦ symHor1 g (ψ z)) 0 := hs1_cd.differentiableAt (by simp)
    have hs2_d : DifferentiableAt ℝ (fun z ↦ symHor2 g (ψ z)) 0 := hs2_cd.differentiableAt (by simp)
    have hprod : HasFDerivAt (fun z ↦ (a z : ℂ) * symHor1 g (ψ z) + (b z : ℂ) * symHor2 g (ψ z))
        (((a 0 : ℂ) • fderiv ℝ (fun z ↦ symHor1 g (ψ z)) 0 +
          symHor1 g (ψ 0) • fderiv ℝ (fun z ↦ (a z : ℂ)) 0) +
         ((b 0 : ℂ) • fderiv ℝ (fun z ↦ symHor2 g (ψ z)) 0 +
          symHor2 g (ψ 0) • fderiv ℝ (fun z ↦ (b z : ℂ)) 0)) 0 :=
      (ha_c.hasFDerivAt.mul hs1_d.hasFDerivAt).add (hb_c.hasFDerivAt.mul hs2_d.hasFDerivAt)
    rw [hprod.fderiv]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    -- Bound each coefficient and derivative at `0`.
    have hDV_norm : ‖fderiv ℝ (fun z ↦ fderiv ℝ ψ z (X z)) 0 (Y_vec 0)‖ ≤ U.M₂ + U.CTr := by
      have hDf_d : DifferentiableAt ℝ (fderiv ℝ ψ) 0 :=
        (hψ_cd.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
      have hX_d : DifferentiableAt ℝ X 0 := hX_cd.contDiffAt.differentiableAt (by simp)
      have hclm := hDf_d.hasFDerivAt.clm_apply hX_d.hasFDerivAt
      rw [hclm.fderiv]
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
      calc ‖fderiv ℝ ψ 0 (fderiv ℝ X 0 (Y_vec 0)) + fderiv ℝ (fderiv ℝ ψ) 0 (Y_vec 0) (X 0)‖
          ≤ ‖fderiv ℝ ψ 0 (fderiv ℝ X 0 (Y_vec 0))‖ +
            ‖fderiv ℝ (fderiv ℝ ψ) 0 (Y_vec 0) (X 0)‖ := norm_add_le _ _
        _ ≤ U.CTr * 1 + U.M₂ * 1 * 1 := by
            have ht1 : ‖fderiv ℝ (fderiv ℝ ψ) 0 (Y_vec 0) (X 0)‖ ≤ U.M₂ * 1 * 1 :=
              calc ‖fderiv ℝ (fderiv ℝ ψ) 0 (Y_vec 0) (X 0)‖
                  ≤ ‖fderiv ℝ (fderiv ℝ ψ) 0 (Y_vec 0)‖ * ‖X 0‖ :=
                    (fderiv ℝ (fderiv ℝ ψ) 0 (Y_vec 0)).le_opNorm _
                _ ≤ (‖fderiv ℝ (fderiv ℝ ψ) 0‖ * ‖Y_vec 0‖) * ‖X 0‖ :=
                    mul_le_mul_of_nonneg_right
                      ((fderiv ℝ (fderiv ℝ ψ) 0).le_opNorm _) (norm_nonneg _)
                _ ≤ (U.M₂ * 1) * 1 :=
                    mul_le_mul (mul_le_mul hD2ψ0 hY0_norm (norm_nonneg _) U.M₂_nonneg)
                      hX0 (norm_nonneg _) (mul_nonneg U.M₂_nonneg zero_le_one)
            have ht2 : ‖fderiv ℝ ψ 0 (fderiv ℝ X 0 (Y_vec 0))‖ ≤ U.CTr * 1 :=
              calc ‖fderiv ℝ ψ 0 (fderiv ℝ X 0 (Y_vec 0))‖
                  ≤ ‖fderiv ℝ ψ 0‖ * ‖fderiv ℝ X 0 (Y_vec 0)‖ := (fderiv ℝ ψ 0).le_opNorm _
                _ ≤ U.CTr * 1 :=
                    mul_le_mul hDψ0 ((hDX (Y_vec 0)).trans hY0_norm) (norm_nonneg _) U.CTr_pos.le
            exact add_le_add ht2 ht1
        _ = U.M₂ + U.CTr := by ring
    have ha0_le : ‖(a 0 : ℂ)‖ ≤ U.CTr := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc |a 0| ≤ ‖(fderiv ℝ ψ 0 (X 0)).1‖ := Complex.abs_re_le_norm _
        _ ≤ ‖fderiv ℝ ψ 0 (X 0)‖ := norm_fst_le _
        _ ≤ ‖fderiv ℝ ψ 0‖ * ‖X 0‖ := (fderiv ℝ ψ 0).le_opNorm _
        _ ≤ U.CTr * 1 := mul_le_mul hDψ0 hX0 (norm_nonneg _) U.CTr_pos.le
        _ = U.CTr := mul_one _
    have hb0_le : ‖(b 0 : ℂ)‖ ≤ U.CTr := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc |b 0| ≤ ‖(fderiv ℝ ψ 0 (X 0)).1‖ := Complex.abs_im_le_norm _
        _ ≤ ‖fderiv ℝ ψ 0 (X 0)‖ := norm_fst_le _
        _ ≤ ‖fderiv ℝ ψ 0‖ * ‖X 0‖ := (fderiv ℝ ψ 0).le_opNorm _
        _ ≤ U.CTr * 1 := mul_le_mul hDψ0 hX0 (norm_nonneg _) U.CTr_pos.le
        _ = U.CTr := mul_one _
    have hda_le : ‖fderiv ℝ (fun z ↦ (a z : ℂ)) 0 (Y_vec 0)‖ ≤ U.M₂ + U.CTr := by
      have hda : HasFDerivAt (fun z ↦ (a z : ℂ))
          ((Complex.ofRealCLM.comp (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ))).comp
            (fderiv ℝ (fun z ↦ fderiv ℝ ψ z (X z)) 0)) 0 :=
        (Complex.ofRealCLM.comp
          (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ))).hasFDerivAt.comp
            0 (hV_cd.differentiableAt (by simp)).hasFDerivAt
      rw [hda.fderiv]
      simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply,
        ContinuousLinearMap.coe_fst', Complex.norm_real, Real.norm_eq_abs]
      exact ((Complex.abs_re_le_norm _).trans (norm_fst_le _)).trans hDV_norm
    have hdb_le : ‖fderiv ℝ (fun z ↦ (b z : ℂ)) 0 (Y_vec 0)‖ ≤ U.M₂ + U.CTr := by
      have hdb : HasFDerivAt (fun z ↦ (b z : ℂ))
          ((Complex.ofRealCLM.comp (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ))).comp
            (fderiv ℝ (fun z ↦ fderiv ℝ ψ z (X z)) 0)) 0 :=
        (Complex.ofRealCLM.comp
          (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ))).hasFDerivAt.comp
            0 (hV_cd.differentiableAt (by simp)).hasFDerivAt
      rw [hdb.fderiv]
      simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.imCLM_apply,
        ContinuousLinearMap.coe_fst', Complex.norm_real, Real.norm_eq_abs]
      exact ((Complex.abs_im_le_norm _).trans (norm_fst_le _)).trans hDV_norm
    have hψY_split : fderiv ℝ ψ 0 (Y_vec 0) =
        (fderiv ℝ ψ 0 (Y_vec 0)).1.re • symX z₀ + (fderiv ℝ ψ 0 (Y_vec 0)).1.im • symY z₀ := by
      have hpb := transition_symDarbouxForm_pullback U y q h0t (by rwa [hli]) (Y_vec 0)
      rw [hY0_ker] at hpb
      change symDarbouxForm.1 (ψ 0) ![fderiv ℝ ψ 0 (Y_vec 0)] = 0 at hpb
      rw [hψ0] at hpb
      exact eq_smul_symX_add_smul_symY_of_symDarbouxForm_zero hpb
    have hψY_re : |(fderiv ℝ ψ 0 (Y_vec 0)).1.re| ≤ U.CTr := by
      calc |(fderiv ℝ ψ 0 (Y_vec 0)).1.re| ≤ ‖(fderiv ℝ ψ 0 (Y_vec 0)).1‖ :=
            Complex.abs_re_le_norm _
        _ ≤ ‖fderiv ℝ ψ 0 (Y_vec 0)‖ := norm_fst_le _
        _ ≤ ‖fderiv ℝ ψ 0‖ * ‖Y_vec 0‖ := (fderiv ℝ ψ 0).le_opNorm _
        _ ≤ U.CTr * 1 := mul_le_mul hDψ0 hY0_norm (norm_nonneg _) U.CTr_pos.le
        _ = U.CTr := mul_one _
    have hψY_im : |(fderiv ℝ ψ 0 (Y_vec 0)).1.im| ≤ U.CTr := by
      calc |(fderiv ℝ ψ 0 (Y_vec 0)).1.im| ≤ ‖(fderiv ℝ ψ 0 (Y_vec 0)).1‖ :=
            Complex.abs_im_le_norm _
        _ ≤ ‖fderiv ℝ ψ 0 (Y_vec 0)‖ := norm_fst_le _
        _ ≤ ‖fderiv ℝ ψ 0‖ * ‖Y_vec 0‖ := (fderiv ℝ ψ 0).le_opNorm _
        _ ≤ U.CTr * 1 := mul_le_mul hDψ0 hY0_norm (norm_nonneg _) U.CTr_pos.le
        _ = U.CTr := mul_one _
    have hds1_le : ‖fderiv ℝ (fun z ↦ symHor1 g (ψ z)) 0 (Y_vec 0)‖ ≤ 2 * U.CTr * M₂h := by
      have hcomp := (by rw [hψ0]; exact (contDiffAt_symHor1 hg_cd).differentiableAt (by simp) :
        DifferentiableAt ℝ (symHor1 g) (ψ 0)).hasFDerivAt.comp 0
        (hψ_cd.differentiableAt (by simp)).hasFDerivAt
      have hfd1 : fderiv ℝ (fun z ↦ symHor1 g (ψ z)) 0 =
          (fderiv ℝ (symHor1 g) (ψ 0)).comp (fderiv ℝ ψ 0) := hcomp.fderiv
      rw [hfd1]
      change ‖fderiv ℝ (symHor1 g) (ψ 0) (fderiv ℝ ψ 0 (Y_vec 0))‖ ≤ _
      rw [hψ0, hψY_split, map_add, map_smul, map_smul]
      calc ‖(fderiv ℝ ψ 0 (Y_vec 0)).1.re • symHor1 (symHor1 g) z₀ +
              (fderiv ℝ ψ 0 (Y_vec 0)).1.im • symHor2 (symHor1 g) z₀‖
          ≤ ‖(fderiv ℝ ψ 0 (Y_vec 0)).1.re • symHor1 (symHor1 g) z₀‖ +
            ‖(fderiv ℝ ψ 0 (Y_vec 0)).1.im • symHor2 (symHor1 g) z₀‖ := norm_add_le _ _
        _ = |(fderiv ℝ ψ 0 (Y_vec 0)).1.re| * ‖symHor1 (symHor1 g) z₀‖ +
            |(fderiv ℝ ψ 0 (Y_vec 0)).1.im| * ‖symHor2 (symHor1 g) z₀‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ U.CTr * M₂h + U.CTr * M₂h :=
            add_le_add (mul_le_mul hψY_re h11 (norm_nonneg _) U.CTr_pos.le)
              (mul_le_mul hψY_im h21 (norm_nonneg _) U.CTr_pos.le)
        _ = 2 * U.CTr * M₂h := by ring
    have hds2_le : ‖fderiv ℝ (fun z ↦ symHor2 g (ψ z)) 0 (Y_vec 0)‖ ≤ 2 * U.CTr * M₂h := by
      have hcomp := (by rw [hψ0]; exact (contDiffAt_symHor2 hg_cd).differentiableAt (by simp) :
        DifferentiableAt ℝ (symHor2 g) (ψ 0)).hasFDerivAt.comp 0
        (hψ_cd.differentiableAt (by simp)).hasFDerivAt
      have hfd2 : fderiv ℝ (fun z ↦ symHor2 g (ψ z)) 0 =
          (fderiv ℝ (symHor2 g) (ψ 0)).comp (fderiv ℝ ψ 0) := hcomp.fderiv
      rw [hfd2]
      change ‖fderiv ℝ (symHor2 g) (ψ 0) (fderiv ℝ ψ 0 (Y_vec 0))‖ ≤ _
      rw [hψ0, hψY_split, map_add, map_smul, map_smul]
      calc ‖(fderiv ℝ ψ 0 (Y_vec 0)).1.re • symHor1 (symHor2 g) z₀ +
              (fderiv ℝ ψ 0 (Y_vec 0)).1.im • symHor2 (symHor2 g) z₀‖
          ≤ ‖(fderiv ℝ ψ 0 (Y_vec 0)).1.re • symHor1 (symHor2 g) z₀‖ +
            ‖(fderiv ℝ ψ 0 (Y_vec 0)).1.im • symHor2 (symHor2 g) z₀‖ := norm_add_le _ _
        _ = |(fderiv ℝ ψ 0 (Y_vec 0)).1.re| * ‖symHor1 (symHor2 g) z₀‖ +
            |(fderiv ℝ ψ 0 (Y_vec 0)).1.im| * ‖symHor2 (symHor2 g) z₀‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ U.CTr * M₂h + U.CTr * M₂h :=
            add_le_add (mul_le_mul hψY_re h12 (norm_nonneg _) U.CTr_pos.le)
              (mul_le_mul hψY_im h22 (norm_nonneg _) U.CTr_pos.le)
        _ = 2 * U.CTr * M₂h := by ring
    have ht1 : ‖(a 0 : ℂ) * fderiv ℝ (fun z ↦ symHor1 g (ψ z)) 0 (Y_vec 0) +
        symHor1 g (ψ 0) * fderiv ℝ (fun z ↦ (a z : ℂ)) 0 (Y_vec 0)‖ ≤
        U.CTr * (2 * U.CTr * M₂h) + M₁ * (U.M₂ + U.CTr) := by
      rw [hψ0]
      calc _ ≤ ‖(a 0 : ℂ)‖ * ‖fderiv ℝ (fun z ↦ symHor1 g (ψ z)) 0 (Y_vec 0)‖ +
              ‖symHor1 g z₀‖ * ‖fderiv ℝ (fun z ↦ (a z : ℂ)) 0 (Y_vec 0)‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ U.CTr * (2 * U.CTr * M₂h) + M₁ * (U.M₂ + U.CTr) :=
            add_le_add (mul_le_mul ha0_le hds1_le (norm_nonneg _) U.CTr_pos.le)
              (mul_le_mul h1 hda_le (norm_nonneg _) hM₁)
    have ht2 : ‖(b 0 : ℂ) * fderiv ℝ (fun z ↦ symHor2 g (ψ z)) 0 (Y_vec 0) +
        symHor2 g (ψ 0) * fderiv ℝ (fun z ↦ (b z : ℂ)) 0 (Y_vec 0)‖ ≤
        U.CTr * (2 * U.CTr * M₂h) + M₁ * (U.M₂ + U.CTr) := by
      rw [hψ0]
      calc _ ≤ ‖(b 0 : ℂ)‖ * ‖fderiv ℝ (fun z ↦ symHor2 g (ψ z)) 0 (Y_vec 0)‖ +
              ‖symHor2 g z₀‖ * ‖fderiv ℝ (fun z ↦ (b z : ℂ)) 0 (Y_vec 0)‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ U.CTr * (2 * U.CTr * M₂h) + M₁ * (U.M₂ + U.CTr) :=
            add_le_add (mul_le_mul hb0_le hds2_le (norm_nonneg _) U.CTr_pos.le)
              (mul_le_mul h2 hdb_le (norm_nonneg _) hM₁)
    calc _ ≤ (U.CTr * (2 * U.CTr * M₂h) + M₁ * (U.M₂ + U.CTr)) +
            (U.CTr * (2 * U.CTr * M₂h) + M₁ * (U.M₂ + U.CTr)) :=
          (norm_add_le _ _).trans (add_le_add ht1 ht2)
      _ = 2 * (U.M₂ + U.CTr) * M₁ + 4 * U.CTr ^ 2 * M₂h := by ring
  have hX0_norm : ‖symX 0‖ ≤ 1 := by simp [symX_def, Prod.norm_def]
  have hY0_norm : ‖symY 0‖ ≤ 1 := by simp [symY_def, Prod.norm_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hstep symX symX contDiff_symX symDarbouxForm_symX hX0_norm norm_fderiv_symX_le
      (Or.inl (by simp [symX_def]))
  · exact hstep symY symX contDiff_symY symDarbouxForm_symY hY0_norm norm_fderiv_symY_le
      (Or.inl (by simp [symX_def]))
  · exact hstep symX symY contDiff_symX symDarbouxForm_symX hX0_norm norm_fderiv_symX_le
      (Or.inr (by simp [symY_def]))
  · exact hstep symY symY contDiff_symY symDarbouxForm_symY hY0_norm norm_fderiv_symY_le
      (Or.inr (by simp [symY_def]))

end HorizontalCalculus

end PaperLib.Contact
