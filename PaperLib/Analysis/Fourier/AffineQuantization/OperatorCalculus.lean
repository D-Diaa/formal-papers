/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.AffineQuantization.FourierCalculus
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Punctured-Plane Test Functions and Canonical Operators

This module develops the smooth compactly supported test-function space
$C_c^\infty(\mathbb{C} \setminus \{0\}, \mathbb{C})$ and canonical position and momentum
operators on the punctured plane:

1. **Punctured-plane test-function space (`PuncturedPlaneTestFun`)**: complex-valued $C^\infty$
   functions on $\mathbb{C}$ with compact support disjoint from the origin $0$, equipped with
   `FunLike`, `AddCommGroup`, `Module ℂ`, `Nontrivial` (witnessed by a radial smooth bump
   supported in $1 \le \|\mathbf{x}\| \le 2$), the $L^2(\mathbb{C}, \mathrm{d}^2\mathbf{x})$
   embedding `PuncturedPlaneTestFun.toLp`, and the inner product `PuncturedPlaneTestFun.inner`.
2. **Canonical operators, commutation relations, and formal symmetry**: position operators
   `PuncturedPlaneTestFun.pos1Op` and `PuncturedPlaneTestFun.pos2Op`, inverse-radius-squared
   multiplication `PuncturedPlaneTestFun.invNormSqOp`, linear inverse-norm-squared operators
   `PuncturedPlaneTestFun.mulInvNormSqLinOp`, momentum operators
   `PuncturedPlaneTestFun.mom1Op` and `PuncturedPlaneTestFun.mom2Op`, the canonical commutation
   relations `[Q_j, P_k] = i \delta_{jk} I`, and formal symmetry of $P_1, P_2$ via planar
   integration by parts.

## Main declarations

* `PaperLib.AffineQuantization.PuncturedPlaneTestFun`,
  `PaperLib.AffineQuantization.PuncturedPlaneTestFun.radialAnnulusBump`,
  `PaperLib.AffineQuantization.PuncturedPlaneTestFun.toLp`,
  `PaperLib.AffineQuantization.PuncturedPlaneTestFun.inner`,
  `PaperLib.AffineQuantization.PuncturedPlaneTestFun.inner_toLp`.
* `PaperLib.AffineQuantization.PuncturedPlaneTestFun.pos1Op`,
  `PaperLib.AffineQuantization.PuncturedPlaneTestFun.pos2Op`,
  `PaperLib.AffineQuantization.PuncturedPlaneTestFun.invNormSqOp`,
  `PaperLib.AffineQuantization.PuncturedPlaneTestFun.mulInvNormSqLinOp`,
  `PaperLib.AffineQuantization.PuncturedPlaneTestFun.mom1Op`,
  `PaperLib.AffineQuantization.PuncturedPlaneTestFun.mom2Op`.
* `PaperLib.AffineQuantization.PuncturedPlaneTestFun.commutator_pos1_mom1`,
  `PaperLib.AffineQuantization.PuncturedPlaneTestFun.commutator_pos1_mom2`,
  `PaperLib.AffineQuantization.PuncturedPlaneTestFun.commutator_pos2_mom1`,
  `PaperLib.AffineQuantization.PuncturedPlaneTestFun.commutator_pos2_mom2`,
  `PaperLib.AffineQuantization.PuncturedPlaneTestFun.symmetric_mom1Op`,
  `PaperLib.AffineQuantization.PuncturedPlaneTestFun.symmetric_mom2Op`.

## References

* Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory
  and Fourier Analysis*, Springer, 2003.
* Jean-Pierre Gazeau, Tomoi Koide, and Romain Murenzi, *2-D covariant affine integral
  quantization(s)*, Advances in Operator Theory (2020), `doi:10.1007/s43036-020-00039-9`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff InnerProductSpace Real

namespace PaperLib.AffineQuantization

/-! ### 1. Punctured-Plane Test-Function Space -/

/-- Smooth compactly supported complex-valued test functions on the punctured plane `ℂ \ {0}`,
represented by `C^∞` functions `ℂ → ℂ` whose topological support is compact and avoids `0`. -/
@[ext]
structure PuncturedPlaneTestFun where
  /-- The underlying complex-valued function on `ℂ`. -/
  toFun : ℂ → ℂ
  /-- Smoothness (`C^∞`) on `ℂ` viewed as a real normed space. -/
  contDiff' : ContDiff ℝ ∞ toFun
  /-- Compactness of the topological support in `ℂ`. -/
  hasCompactSupport' : HasCompactSupport toFun
  /-- Exclusion of the origin `0` from the topological support. -/
  zero_notMem_tsupport' : (0 : ℂ) ∉ tsupport toFun

namespace PuncturedPlaneTestFun

instance instFunLike : FunLike PuncturedPlaneTestFun ℂ ℂ where
  coe φ := φ.toFun
  coe_injective φ₁ φ₂ h := by cases φ₁; cases φ₂; congr

@[simp]
theorem coe_mk (f : ℂ → ℂ) (hc : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hz : (0 : ℂ) ∉ tsupport f) :
    ((⟨f, hc, hs, hz⟩ : PuncturedPlaneTestFun) : ℂ → ℂ) = f := by
  rfl

@[ext]
theorem ext_apply {φ₁ φ₂ : PuncturedPlaneTestFun} (h : ∀ x : ℂ, φ₁ x = φ₂ x) : φ₁ = φ₂ :=
  DFunLike.ext φ₁ φ₂ h

protected theorem contDiff (φ : PuncturedPlaneTestFun) : ContDiff ℝ ∞ (φ : ℂ → ℂ) :=
  φ.contDiff'

protected theorem continuous (φ : PuncturedPlaneTestFun) : Continuous (φ : ℂ → ℂ) :=
  φ.contDiff'.continuous

protected theorem differentiable (φ : PuncturedPlaneTestFun) : Differentiable ℝ (φ : ℂ → ℂ) :=
  φ.contDiff'.differentiable (by simp)

protected theorem differentiableAt (φ : PuncturedPlaneTestFun) {x : ℂ} :
    DifferentiableAt ℝ (φ : ℂ → ℂ) x :=
  φ.differentiable.differentiableAt

protected theorem hasCompactSupport (φ : PuncturedPlaneTestFun) :
    HasCompactSupport (φ : ℂ → ℂ) :=
  φ.hasCompactSupport'

protected theorem zero_notMem_tsupport (φ : PuncturedPlaneTestFun) :
    (0 : ℂ) ∉ tsupport (φ : ℂ → ℂ) :=
  φ.zero_notMem_tsupport'

/-- Any punctured-plane test function vanishes identically on a neighborhood of `0`. -/
theorem eventuallyEq_zero_nhds_zero (φ : PuncturedPlaneTestFun) :
    (φ : ℂ → ℂ) =ᶠ[𝓝 0] 0 :=
  Filter.eventually_of_mem
    ((isClosed_tsupport (f := (φ : ℂ → ℂ))).isOpen_compl.mem_nhds φ.zero_notMem_tsupport')
    fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx

@[simp]
theorem apply_zero (φ : PuncturedPlaneTestFun) : φ 0 = 0 :=
  image_eq_zero_of_notMem_tsupport φ.zero_notMem_tsupport'

instance instZero : Zero PuncturedPlaneTestFun where
  zero :=
    { toFun := 0
      contDiff' := contDiff_const
      hasCompactSupport' := HasCompactSupport.zero
      zero_notMem_tsupport' := by simp }

instance : IsZeroApply PuncturedPlaneTestFun where

instance instAdd : Add PuncturedPlaneTestFun where
  add φ₁ φ₂ :=
    { toFun := φ₁ + φ₂
      contDiff' := φ₁.contDiff'.add φ₂.contDiff'
      hasCompactSupport' := φ₁.hasCompactSupport'.add φ₂.hasCompactSupport'
      zero_notMem_tsupport' := fun h ↦
        (tsupport_add (φ₁ : ℂ → ℂ) φ₂ h).elim φ₁.zero_notMem_tsupport' φ₂.zero_notMem_tsupport' }

instance : IsAddApply PuncturedPlaneTestFun where

instance instNeg : Neg PuncturedPlaneTestFun where
  neg φ :=
    { toFun := -φ
      contDiff' := φ.contDiff'.neg
      hasCompactSupport' := φ.hasCompactSupport'.neg
      zero_notMem_tsupport' := by rw [tsupport_neg]; exact φ.zero_notMem_tsupport' }

instance : IsNegApply PuncturedPlaneTestFun where

instance instSub : Sub PuncturedPlaneTestFun where
  sub φ₁ φ₂ :=
    { toFun := φ₁ - φ₂
      contDiff' := φ₁.contDiff'.sub φ₂.contDiff'
      hasCompactSupport' := φ₁.hasCompactSupport'.sub φ₂.hasCompactSupport'
      zero_notMem_tsupport' := fun h ↦
        (tsupport_sub (φ₁ : ℂ → ℂ) φ₂ h).elim φ₁.zero_notMem_tsupport' φ₂.zero_notMem_tsupport' }

instance : IsSubApply PuncturedPlaneTestFun where

instance instSMulNat : SMul ℕ PuncturedPlaneTestFun where
  smul n φ :=
    { toFun := fun x ↦ n • φ x
      contDiff' := by
        convert (contDiff_const (c := (n : ℂ))).mul φ.contDiff' using 1
        ext x
        simp only [nsmul_eq_mul, mul_eq_mul_left_iff, Nat.cast_eq_zero]
        left; rfl
      hasCompactSupport' := by
        convert φ.hasCompactSupport'.mul_left (f := fun _ : ℂ ↦ (n : ℂ)) using 1
        ext x
        simp only [nsmul_eq_mul, Pi.mul_apply, mul_eq_mul_left_iff, Nat.cast_eq_zero]
        left; rfl
      zero_notMem_tsupport' := by
        have h : (fun x : ℂ ↦ n • φ x) = fun x : ℂ ↦ (n : ℂ) * φ x := by
          ext x; simp only [nsmul_eq_mul]
        rw [h]
        exact fun h0 ↦ φ.zero_notMem_tsupport'
          (tsupport_mul_subset_right (f := fun _ : ℂ ↦ (n : ℂ)) (g := (φ : ℂ → ℂ)) h0) }

instance : IsSMulApply ℕ PuncturedPlaneTestFun where

instance instSMulInt : SMul ℤ PuncturedPlaneTestFun where
  smul z φ :=
    { toFun := fun x ↦ z • φ x
      contDiff' := by
        convert (contDiff_const (c := (z : ℂ))).mul φ.contDiff' using 1
        ext x
        simp only [zsmul_eq_mul, mul_eq_mul_left_iff, Int.cast_eq_zero]
        left; rfl
      hasCompactSupport' := by
        convert φ.hasCompactSupport'.mul_left (f := fun _ : ℂ ↦ (z : ℂ)) using 1
        ext x
        simp only [zsmul_eq_mul, Pi.mul_apply, mul_eq_mul_left_iff, Int.cast_eq_zero]
        left; rfl
      zero_notMem_tsupport' := by
        have h : (fun x : ℂ ↦ z • φ x) = fun x : ℂ ↦ (z : ℂ) * φ x := by
          ext x; simp only [zsmul_eq_mul]
        rw [h]
        exact fun h0 ↦ φ.zero_notMem_tsupport'
          (tsupport_mul_subset_right (f := fun _ : ℂ ↦ (z : ℂ)) (g := (φ : ℂ → ℂ)) h0) }

instance : IsSMulApply ℤ PuncturedPlaneTestFun where

instance instSMulComplex : SMul ℂ PuncturedPlaneTestFun where
  smul c φ :=
    { toFun := fun x ↦ c * φ x
      contDiff' := contDiff_const.mul φ.contDiff'
      hasCompactSupport' := φ.hasCompactSupport'.mul_left
      zero_notMem_tsupport' := fun h ↦
        φ.zero_notMem_tsupport'
          (tsupport_mul_subset_right (f := fun _ : ℂ ↦ c) (g := (φ : ℂ → ℂ)) h) }

instance : IsSMulApply ℂ PuncturedPlaneTestFun where

instance instAddCommGroup : AddCommGroup PuncturedPlaneTestFun :=
  fast_instance% FunLike.addCommGroup

instance instModuleComplex : Module ℂ PuncturedPlaneTestFun :=
  fast_instance% FunLike.module

/-- Radial smooth compactly supported test function supported in the annulus `1 ≤ ‖x‖ ≤ 2`,
constructed from a 1D `ContDiffBump` composed with `x ↦ ‖x‖ ^ 2`. -/
def radialAnnulusBump : PuncturedPlaneTestFun :=
  let base : ContDiffBump (5 / 2 : ℝ) :=
    { rIn := 1 / 2
      rOut := 3 / 2
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  { toFun := fun x ↦ ((base (‖x‖ ^ 2) : ℝ) : ℂ)
    contDiff' := Complex.ofRealCLM.contDiff.comp
      (base.contDiff.comp (contDiff_norm_sq ℝ (E := ℂ)))
    hasCompactSupport' := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 2)
        fun x hx ↦ ?_
      rw [Function.mem_support, ne_eq, Complex.ofReal_eq_zero, ← ne_eq, ← Function.mem_support,
        base.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 < 2 ^ 2 := by dsimp [base] at hx; linarith [hx.2]
      exact ((sq_lt_sq₀ (norm_nonneg x) zero_le_two).mp hsq).le
    zero_notMem_tsupport' := by
      have hsub : tsupport (fun x : ℂ ↦ ((base (‖x‖ ^ 2) : ℝ) : ℂ)) ⊆
          {x : ℂ | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2} := by
        refine closure_minimal (fun x hx ↦ ?_) ?_
        · rw [Function.mem_support, ne_eq, Complex.ofReal_eq_zero, ← ne_eq, ← Function.mem_support,
            base.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hx
          dsimp [base] at hx
          have h1 : (1 : ℝ) ^ 2 < ‖x‖ ^ 2 := by linarith [hx.1]
          have h2 : ‖x‖ ^ 2 < (2 : ℝ) ^ 2 := by linarith [hx.2]
          exact ⟨((sq_lt_sq₀ zero_le_one (norm_nonneg x)).mp h1).le,
            ((sq_lt_sq₀ (norm_nonneg x) zero_le_two).mp h2).le⟩
        · exact (isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const)
      intro h0
      have h := hsub h0
      simp only [Set.mem_ofPred_eq, norm_zero] at h
      linarith [h.1] }

theorem radialAnnulusBump_ne_zero : radialAnnulusBump ≠ 0 := by
  intro h
  have hval := DFunLike.congr_fun h ((3 / 2 : ℝ) : ℂ)
  let base : ContDiffBump (5 / 2 : ℝ) :=
    { rIn := 1 / 2
      rOut := 3 / 2
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  have hmem : ‖((3 / 2 : ℝ) : ℂ)‖ ^ 2 ∈ Metric.closedBall (5 / 2 : ℝ) base.rIn := by
    rw [Metric.mem_closedBall, Real.dist_eq, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    dsimp [base]
    norm_num
  have hone : base (‖((3 / 2 : ℝ) : ℂ)‖ ^ 2) = 1 :=
    base.one_of_mem_closedBall hmem
  change ((base (‖((3 / 2 : ℝ) : ℂ)‖ ^ 2) : ℝ) : ℂ) = 0 at hval
  rw [hone, Complex.ofReal_one] at hval
  exact one_ne_zero hval

instance instNontrivial : Nontrivial PuncturedPlaneTestFun :=
  ⟨⟨radialAnnulusBump, 0, radialAnnulusBump_ne_zero⟩⟩

/-- Every punctured-plane test function is square-integrable on `ℂ`. -/
protected theorem memLp (φ : PuncturedPlaneTestFun) :
    MemLp (φ : ℂ → ℂ) 2 (volume : Measure ℂ) :=
  φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport'

/-- Canonical `ℂ`-linear embedding of `PuncturedPlaneTestFun` into `L²(ℂ, d²x)`. -/
def toLp : PuncturedPlaneTestFun →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℂ) where
  toFun φ := φ.memLp.toLp φ
  map_add' φ₁ φ₂ := by
    refine Lp.ext ?_
    filter_upwards [(φ₁ + φ₂).memLp.coeFn_toLp,
      Lp.coeFn_add (φ₁.memLp.toLp φ₁) (φ₂.memLp.toLp φ₂),
      φ₁.memLp.coeFn_toLp, φ₂.memLp.coeFn_toLp] with x h12 hadd h1 h2
    rw [h12, hadd, Pi.add_apply, h1, h2, add_apply]
  map_smul' c φ := by
    refine Lp.ext ?_
    filter_upwards [(c • φ).memLp.coeFn_toLp,
      Lp.coeFn_smul c (φ.memLp.toLp φ),
      φ.memLp.coeFn_toLp] with x hc hsmul h1
    rw [hc, RingHom.id_apply, hsmul, Pi.smul_apply, h1, smul_apply]

@[simp]
theorem coeFn_toLp (φ : PuncturedPlaneTestFun) :
    (φ.toLp : ℂ → ℂ) =ᵐ[volume] φ :=
  φ.memLp.coeFn_toLp

/-- Complex `L²` inner product on `PuncturedPlaneTestFun`:
`inner φ₁ φ₂ = ∫ x : ℂ, star (φ₁ x) * φ₂ x`. -/
def inner (φ₁ φ₂ : PuncturedPlaneTestFun) : ℂ :=
  ∫ x : ℂ, star (φ₁ x) * φ₂ x

theorem inner_def (φ₁ φ₂ : PuncturedPlaneTestFun) :
    inner φ₁ φ₂ = ∫ x : ℂ, star (φ₁ x) * φ₂ x := by
  rfl

/-- Compatibility of `PuncturedPlaneTestFun.inner` with the Hilbert-space inner product on
`Lp ℂ 2 volume`. -/
theorem inner_toLp (φ₁ φ₂ : PuncturedPlaneTestFun) :
    ⟪φ₁.toLp, φ₂.toLp⟫_ℂ = inner φ₁ φ₂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [φ₁.coeFn_toLp, φ₂.coeFn_toLp] with x hx₁ hx₂
  rw [hx₁, hx₂, RCLike.inner_apply, starRingEnd_apply, mul_comm]

@[simp]
theorem inner_add_left (φ₁ φ₂ φ₃ : PuncturedPlaneTestFun) :
    inner (φ₁ + φ₂) φ₃ = inner φ₁ φ₃ + inner φ₂ φ₃ := by
  rw [← inner_toLp, map_add, _root_.inner_add_left, inner_toLp, inner_toLp]

@[simp]
theorem inner_add_right (φ₁ φ₂ φ₃ : PuncturedPlaneTestFun) :
    inner φ₁ (φ₂ + φ₃) = inner φ₁ φ₂ + inner φ₁ φ₃ := by
  rw [← inner_toLp, map_add, _root_.inner_add_right, inner_toLp, inner_toLp]

@[simp]
theorem inner_smul_left (c : ℂ) (φ₁ φ₂ : PuncturedPlaneTestFun) :
    inner (c • φ₁) φ₂ = star c * inner φ₁ φ₂ := by
  rw [← inner_toLp, map_smul, _root_.inner_smul_left, inner_toLp]
  rfl

@[simp]
theorem inner_smul_right (c : ℂ) (φ₁ φ₂ : PuncturedPlaneTestFun) :
    inner φ₁ (c • φ₂) = c * inner φ₁ φ₂ := by
  rw [← inner_toLp, map_smul, _root_.inner_smul_right, inner_toLp]

/-! ### 2. Canonical Operators, Commutation Relations, and Integration by Parts -/

protected theorem contDiff_mul_of_contDiffOn_punctured {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (φ : PuncturedPlaneTestFun) : ContDiff ℝ ∞ (fun x : ℂ ↦ f x * φ x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [φ.eventuallyEq_zero_nhds_zero] with y hy
    simp [hy]
  · exact (hf x hx).contDiffAt (isOpen_ne.mem_nhds hx) |>.mul φ.contDiff'.contDiffAt

/-- Multiplication operator on `PuncturedPlaneTestFun` by any function `f : ℂ → ℂ` that is smooth
(`C^∞`) on the punctured plane `ℂ \ {0}`. -/
def mulSmoothOp (f : ℂ → ℂ) (hf : ContDiffOn ℝ ∞ f {0}ᶜ) :
    PuncturedPlaneTestFun →ₗ[ℂ] PuncturedPlaneTestFun where
  toFun φ :=
    { toFun := fun x ↦ f x * φ x
      contDiff' := PuncturedPlaneTestFun.contDiff_mul_of_contDiffOn_punctured hf φ
      hasCompactSupport' := φ.hasCompactSupport'.mul_left
      zero_notMem_tsupport' := fun h ↦
        φ.zero_notMem_tsupport' (tsupport_mul_subset_right (f := f) (g := (φ : ℂ → ℂ)) h) }
  map_add' φ₁ φ₂ := by ext x; simp [mul_add]
  map_smul' c φ := by ext x; simp; ring

@[simp]
theorem mulSmoothOp_apply (f : ℂ → ℂ) (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (φ : PuncturedPlaneTestFun) (x : ℂ) :
    mulSmoothOp f hf φ x = f x * φ x := by
  rfl

/-- First Cartesian position operator `Q₁ φ x = x.re * φ x` on `PuncturedPlaneTestFun`. -/
def pos1Op : PuncturedPlaneTestFun →ₗ[ℂ] PuncturedPlaneTestFun :=
  mulSmoothOp (fun x : ℂ ↦ (x.re : ℂ))
    (Complex.ofRealCLM.comp Complex.reCLM).contDiff.contDiffOn

@[simp]
theorem pos1Op_apply (φ : PuncturedPlaneTestFun) (x : ℂ) :
    pos1Op φ x = (x.re : ℂ) * φ x := by
  rfl

/-- Second Cartesian position operator `Q₂ φ x = x.im * φ x` on `PuncturedPlaneTestFun`. -/
def pos2Op : PuncturedPlaneTestFun →ₗ[ℂ] PuncturedPlaneTestFun :=
  mulSmoothOp (fun x : ℂ ↦ (x.im : ℂ))
    (Complex.ofRealCLM.comp Complex.imCLM).contDiff.contDiffOn

@[simp]
theorem pos2Op_apply (φ : PuncturedPlaneTestFun) (x : ℂ) :
    pos2Op φ x = (x.im : ℂ) * φ x := by
  rfl

/-- Inverse radius-squared multiplication operator `Q⁻² φ x = ‖x‖⁻² * φ x` on
`PuncturedPlaneTestFun`. -/
def invNormSqOp : PuncturedPlaneTestFun →ₗ[ℂ] PuncturedPlaneTestFun :=
  mulSmoothOp (fun x : ℂ ↦ ((‖x‖ ^ 2 : ℝ)⁻¹ : ℂ))
    (by
      convert Complex.ofRealCLM.contDiff.comp_contDiffOn
        (ContDiffOn.inv ((contDiff_norm_sq ℝ (E := ℂ) (n := ∞)).contDiffOn (s := {0}ᶜ))
          fun x hx ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)) using 1
      ext x; simp)

@[simp]
theorem invNormSqOp_apply (φ : PuncturedPlaneTestFun) (x : ℂ) :
    invNormSqOp φ x = ((‖x‖ ^ 2 : ℝ)⁻¹ : ℂ) * φ x := by
  rfl

protected theorem contDiff_cPartial1 (φ : PuncturedPlaneTestFun) :
    ContDiff ℝ ∞ (cPartial1 φ) := by
  have h : cPartial1 φ = fun z : ℂ ↦ fderiv ℝ (φ : ℂ → ℂ) z 1 :=
    funext fun _ ↦ cPartial1_eq_fderiv φ.differentiableAt
  rw [h]
  exact (φ.contDiff'.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

protected theorem contDiff_cPartial2 (φ : PuncturedPlaneTestFun) :
    ContDiff ℝ ∞ (cPartial2 φ) := by
  have h : cPartial2 φ = fun z : ℂ ↦ fderiv ℝ (φ : ℂ → ℂ) z Complex.I :=
    funext fun _ ↦ cPartial2_eq_fderiv φ.differentiableAt
  rw [h]
  exact (φ.contDiff'.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

protected theorem tsupport_cPartial1_subset (φ : PuncturedPlaneTestFun) :
    tsupport (cPartial1 φ) ⊆ tsupport (φ : ℂ → ℂ) := by
  refine closure_minimal (fun z hz ↦ ?_) (isClosed_tsupport (f := (φ : ℂ → ℂ)))
  by_contra hnz
  have hev : (φ : ℂ → ℂ) =ᶠ[𝓝 z] 0 :=
    Filter.eventually_of_mem
      ((isClosed_tsupport (f := (φ : ℂ → ℂ))).isOpen_compl.mem_nhds hnz)
      fun _ hw ↦ image_eq_zero_of_notMem_tsupport hw
  have h0 : cPartial1 φ z = 0 := by
    rw [cPartial1_eq_fderiv φ.differentiableAt, hev.fderiv_eq]
    simp
  exact hz h0

protected theorem tsupport_cPartial2_subset (φ : PuncturedPlaneTestFun) :
    tsupport (cPartial2 φ) ⊆ tsupport (φ : ℂ → ℂ) := by
  refine closure_minimal (fun z hz ↦ ?_) (isClosed_tsupport (f := (φ : ℂ → ℂ)))
  by_contra hnz
  have hev : (φ : ℂ → ℂ) =ᶠ[𝓝 z] 0 :=
    Filter.eventually_of_mem
      ((isClosed_tsupport (f := (φ : ℂ → ℂ))).isOpen_compl.mem_nhds hnz)
      fun _ hw ↦ image_eq_zero_of_notMem_tsupport hw
  have h0 : cPartial2 φ z = 0 := by
    rw [cPartial2_eq_fderiv φ.differentiableAt, hev.fderiv_eq]
    simp
  exact hz h0

private lemma cPartial1_add_fun {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    cPartial1 (fun w ↦ f w + g w) z = cPartial1 f z + cPartial1 g z := by
  change cPartial1 (f + g) z = cPartial1 f z + cPartial1 g z
  rw [cPartial1_eq_fderiv (hf.add hg), fderiv_add hf hg, _root_.add_apply,
    cPartial1_eq_fderiv hf, cPartial1_eq_fderiv hg]

private lemma cPartial2_add_fun {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    cPartial2 (fun w ↦ f w + g w) z = cPartial2 f z + cPartial2 g z := by
  change cPartial2 (f + g) z = cPartial2 f z + cPartial2 g z
  rw [cPartial2_eq_fderiv (hf.add hg), fderiv_add hf hg, _root_.add_apply,
    cPartial2_eq_fderiv hf, cPartial2_eq_fderiv hg]

private lemma cPartial1_const_mul_fun (c : ℂ) {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    cPartial1 (fun w ↦ c * f w) z = c * cPartial1 f z := by
  have hd : DifferentiableAt ℝ (fun w ↦ c * f w) z := hf.const_mul c
  rw [cPartial1_eq_fderiv hd, cPartial1_eq_fderiv hf]
  have h := (hf.hasFDerivAt.const_mul c).fderiv
  rw [h, _root_.smul_apply, smul_eq_mul]

private lemma cPartial2_const_mul_fun (c : ℂ) {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    cPartial2 (fun w ↦ c * f w) z = c * cPartial2 f z := by
  have hd : DifferentiableAt ℝ (fun w ↦ c * f w) z := hf.const_mul c
  rw [cPartial2_eq_fderiv hd, cPartial2_eq_fderiv hf]
  have h := (hf.hasFDerivAt.const_mul c).fderiv
  rw [h, _root_.smul_apply, smul_eq_mul]

/-- First canonical momentum operator `P₁ φ x = -I * ∂₁ φ x` on `PuncturedPlaneTestFun`. -/
def mom1Op : PuncturedPlaneTestFun →ₗ[ℂ] PuncturedPlaneTestFun where
  toFun φ :=
    { toFun := fun x ↦ -Complex.I * cPartial1 φ x
      contDiff' := contDiff_const.mul φ.contDiff_cPartial1
      hasCompactSupport' := HasCompactSupport.mul_left
        (φ.hasCompactSupport'.of_isClosed_subset
          (isClosed_tsupport (f := cPartial1 φ)) φ.tsupport_cPartial1_subset)
      zero_notMem_tsupport' := fun h ↦
        φ.zero_notMem_tsupport' (φ.tsupport_cPartial1_subset
          (tsupport_mul_subset_right (f := fun _ : ℂ ↦ -Complex.I)
            (g := cPartial1 φ) h)) }
  map_add' φ₁ φ₂ := by
    ext x
    simp only [coe_mk, add_apply]
    have hd1 := φ₁.differentiableAt (x := x)
    have hd2 := φ₂.differentiableAt (x := x)
    have h1 := cPartial1_eq_fderiv (hd1.add hd2)
    change -Complex.I * cPartial1 ((φ₁ : ℂ → ℂ) + φ₂) x =
      -Complex.I * cPartial1 φ₁ x + -Complex.I * cPartial1 φ₂ x
    rw [h1, fderiv_add hd1 hd2, _root_.add_apply,
      cPartial1_eq_fderiv hd1, cPartial1_eq_fderiv hd2]
    ring
  map_smul' c φ := by
    ext x
    simp only [coe_mk, smul_apply, RingHom.id_apply, smul_eq_mul]
    have hsmul : (⇑(c • φ) : ℂ → ℂ) = fun w ↦ c * φ w := rfl
    have hd : DifferentiableAt ℝ (fun w ↦ c * φ w) x := φ.differentiableAt.const_mul c
    rw [hsmul, cPartial1_eq_fderiv hd, (φ.differentiableAt.hasFDerivAt.const_mul c).fderiv,
      _root_.smul_apply, smul_eq_mul, cPartial1_eq_fderiv φ.differentiableAt]
    ring

@[simp]
theorem mom1Op_apply (φ : PuncturedPlaneTestFun) (x : ℂ) :
    mom1Op φ x = -Complex.I * cPartial1 φ x := by
  rfl

/-- Second canonical momentum operator `P₂ φ x = -I * ∂₂ φ x` on `PuncturedPlaneTestFun`. -/
def mom2Op : PuncturedPlaneTestFun →ₗ[ℂ] PuncturedPlaneTestFun where
  toFun φ :=
    { toFun := fun x ↦ -Complex.I * cPartial2 φ x
      contDiff' := contDiff_const.mul φ.contDiff_cPartial2
      hasCompactSupport' := HasCompactSupport.mul_left
        (φ.hasCompactSupport'.of_isClosed_subset
          (isClosed_tsupport (f := cPartial2 φ)) φ.tsupport_cPartial2_subset)
      zero_notMem_tsupport' := fun h ↦
        φ.zero_notMem_tsupport' (φ.tsupport_cPartial2_subset
          (tsupport_mul_subset_right (f := fun _ : ℂ ↦ -Complex.I)
            (g := cPartial2 φ) h)) }
  map_add' φ₁ φ₂ := by
    ext x
    simp only [coe_mk, add_apply]
    have hd1 := φ₁.differentiableAt (x := x)
    have hd2 := φ₂.differentiableAt (x := x)
    have h1 := cPartial2_eq_fderiv (hd1.add hd2)
    change -Complex.I * cPartial2 ((φ₁ : ℂ → ℂ) + φ₂) x =
      -Complex.I * cPartial2 φ₁ x + -Complex.I * cPartial2 φ₂ x
    rw [h1, fderiv_add hd1 hd2, _root_.add_apply,
      cPartial2_eq_fderiv hd1, cPartial2_eq_fderiv hd2]
    ring
  map_smul' c φ := by
    ext x
    simp only [coe_mk, smul_apply, RingHom.id_apply, smul_eq_mul]
    have hsmul : (⇑(c • φ) : ℂ → ℂ) = fun w ↦ c * φ w := rfl
    have hd : DifferentiableAt ℝ (fun w ↦ c * φ w) x := φ.differentiableAt.const_mul c
    rw [hsmul, cPartial2_eq_fderiv hd, (φ.differentiableAt.hasFDerivAt.const_mul c).fderiv,
      _root_.smul_apply, smul_eq_mul, cPartial2_eq_fderiv φ.differentiableAt]
    ring

@[simp]
theorem mom2Op_apply (φ : PuncturedPlaneTestFun) (x : ℂ) :
    mom2Op φ x = -Complex.I * cPartial2 φ x := by
  rfl

private lemma hasDerivAt_cPartial1_line {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ ↦ f (z + t)) (cPartial1 f z) 0 := by
  rw [cPartial1_eq_fderiv hf]
  have hz : HasFDerivAt f (fderiv ℝ f z) (z + ((0 : ℝ) : ℂ)) := by simpa using hf.hasFDerivAt
  exact hz.comp_hasDerivAt 0 (by simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add z)

private lemma hasDerivAt_cPartial2_line {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ ↦ f (z + t * Complex.I)) (cPartial2 f z) 0 := by
  rw [cPartial2_eq_fderiv hf]
  have hz : HasFDerivAt f (fderiv ℝ f z) (z + ((0 : ℝ) : ℂ) * Complex.I) := by
    simpa using hf.hasFDerivAt
  exact hz.comp_hasDerivAt 0
    (by simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add z)

private lemma cPartial1_mul_fun {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    cPartial1 (fun w ↦ f w * g w) z =
      cPartial1 f z * g z + f z * cPartial1 g z := by
  have hfg : DifferentiableAt ℝ (fun w ↦ f w * g w) z := hf.mul hg
  simpa using (hasDerivAt_cPartial1_line hfg).unique
    ((hasDerivAt_cPartial1_line hf).mul (hasDerivAt_cPartial1_line hg))

private lemma cPartial2_mul_fun {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    cPartial2 (fun w ↦ f w * g w) z =
      cPartial2 f z * g z + f z * cPartial2 g z := by
  have hfg : DifferentiableAt ℝ (fun w ↦ f w * g w) z := hf.mul hg
  simpa using (hasDerivAt_cPartial2_line hfg).unique
    ((hasDerivAt_cPartial2_line hf).mul (hasDerivAt_cPartial2_line hg))

private lemma differentiableAt_re (z : ℂ) : DifferentiableAt ℝ (fun w : ℂ ↦ (w.re : ℂ)) z :=
  (Complex.ofRealCLM.comp Complex.reCLM).differentiableAt

private lemma differentiableAt_im (z : ℂ) : DifferentiableAt ℝ (fun w : ℂ ↦ (w.im : ℂ)) z :=
  (Complex.ofRealCLM.comp Complex.imCLM).differentiableAt

private lemma cPartial1_re (z : ℂ) : cPartial1 (fun w : ℂ ↦ (w.re : ℂ)) z = 1 := by
  change cPartial1 (Complex.ofRealCLM.comp Complex.reCLM) z = 1
  rw [cPartial1_eq_fderiv (Complex.ofRealCLM.comp Complex.reCLM).differentiableAt]
  simp

private lemma cPartial2_re (z : ℂ) : cPartial2 (fun w : ℂ ↦ (w.re : ℂ)) z = 0 := by
  change cPartial2 (Complex.ofRealCLM.comp Complex.reCLM) z = 0
  rw [cPartial2_eq_fderiv (Complex.ofRealCLM.comp Complex.reCLM).differentiableAt]
  simp

private lemma cPartial1_im (z : ℂ) : cPartial1 (fun w : ℂ ↦ (w.im : ℂ)) z = 0 := by
  change cPartial1 (Complex.ofRealCLM.comp Complex.imCLM) z = 0
  rw [cPartial1_eq_fderiv (Complex.ofRealCLM.comp Complex.imCLM).differentiableAt]
  simp

private lemma cPartial2_im (z : ℂ) : cPartial2 (fun w : ℂ ↦ (w.im : ℂ)) z = 1 := by
  change cPartial2 (Complex.ofRealCLM.comp Complex.imCLM) z = 1
  rw [cPartial2_eq_fderiv (Complex.ofRealCLM.comp Complex.imCLM).differentiableAt]
  simp

/-- Canonical commutation relation `[Q₁, P₁] = i I` on `PuncturedPlaneTestFun`. -/
theorem commutator_pos1_mom1 :
    pos1Op ∘ₗ mom1Op - mom1Op ∘ₗ pos1Op = Complex.I • LinearMap.id := by
  ext φ x
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_apply, smul_apply, smul_eq_mul, pos1Op_apply, mom1Op_apply]
  rw [show ((pos1Op φ : PuncturedPlaneTestFun) : ℂ → ℂ) = fun w ↦ (w.re : ℂ) * φ w from rfl,
    cPartial1_mul_fun (differentiableAt_re x) φ.differentiableAt, cPartial1_re]
  ring

/-- Canonical commutation relation `[Q₁, P₂] = 0` on `PuncturedPlaneTestFun`. -/
theorem commutator_pos1_mom2 :
    pos1Op ∘ₗ mom2Op - mom2Op ∘ₗ pos1Op = 0 := by
  ext φ x
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    sub_apply, zero_apply, pos1Op_apply, mom2Op_apply]
  rw [show ((pos1Op φ : PuncturedPlaneTestFun) : ℂ → ℂ) = fun w ↦ (w.re : ℂ) * φ w from rfl,
    cPartial2_mul_fun (differentiableAt_re x) φ.differentiableAt, cPartial2_re]
  ring

/-- Canonical commutation relation `[Q₂, P₁] = 0` on `PuncturedPlaneTestFun`. -/
theorem commutator_pos2_mom1 :
    pos2Op ∘ₗ mom1Op - mom1Op ∘ₗ pos2Op = 0 := by
  ext φ x
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    sub_apply, zero_apply, pos2Op_apply, mom1Op_apply]
  rw [show ((pos2Op φ : PuncturedPlaneTestFun) : ℂ → ℂ) = fun w ↦ (w.im : ℂ) * φ w from rfl,
    cPartial1_mul_fun (differentiableAt_im x) φ.differentiableAt, cPartial1_im]
  ring

/-- Canonical commutation relation `[Q₂, P₂] = i I` on `PuncturedPlaneTestFun`. -/
theorem commutator_pos2_mom2 :
    pos2Op ∘ₗ mom2Op - mom2Op ∘ₗ pos2Op = Complex.I • LinearMap.id := by
  ext φ x
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_apply, smul_apply, smul_eq_mul, pos2Op_apply, mom2Op_apply]
  rw [show ((pos2Op φ : PuncturedPlaneTestFun) : ℂ → ℂ) = fun w ↦ (w.im : ℂ) * φ w from rfl,
    cPartial2_mul_fun (differentiableAt_im x) φ.differentiableAt, cPartial2_im]
  ring

private lemma hasDerivAt_horiz_line (φ : PuncturedPlaneTestFun) (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ φ ((t : ℂ) + (y : ℂ) * Complex.I))
      (cPartial1 φ ((x : ℂ) + (y : ℂ) * Complex.I)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * Complex.I) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp.add_const ((y : ℂ) * Complex.I)
  rw [cPartial1_eq_fderiv (φ.differentiableAt (x := (x : ℂ) + (y : ℂ) * Complex.I))]
  exact (φ.differentiableAt
    (x := (x : ℂ) + (y : ℂ) * Complex.I)).hasFDerivAt.comp_hasDerivAt x hlin

private lemma hasDerivAt_vert_line (φ : PuncturedPlaneTestFun) (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ φ ((x : ℂ) + (t : ℂ) * Complex.I))
      (cPartial2 φ ((x : ℂ) + (y : ℂ) * Complex.I)) y := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
    simpa using ((hasDerivAt_id y).ofReal_comp.mul_const Complex.I).const_add (x : ℂ)
  rw [cPartial2_eq_fderiv (φ.differentiableAt (x := (x : ℂ) + (y : ℂ) * Complex.I))]
  exact (φ.differentiableAt
    (x := (x : ℂ) + (y : ℂ) * Complex.I)).hasFDerivAt.comp_hasDerivAt y hlin

private lemma hasCompactSupport_horiz_slice {F : ℂ → ℂ} (hF : HasCompactSupport F) (y : ℝ) :
    HasCompactSupport (fun t : ℝ ↦ F ((t : ℂ) + (y : ℂ) * Complex.I)) := by
  obtain ⟨R, hR⟩ := hF.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
    fun t ht ↦ ?_
  have hmem : (t : ℂ) + (y : ℂ) * Complex.I ∈ Metric.closedBall (0 : ℂ) R :=
    hR (subset_tsupport F ht)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have hre : ‖((t : ℂ) + (y : ℂ) * Complex.I).re‖ ≤ R :=
    (Complex.abs_re_le_norm _).trans hmem
  have hre_eq : ((t : ℂ) + (y : ℂ) * Complex.I).re = t := by simp
  rw [hre_eq, Real.norm_eq_abs, abs_le] at hre
  exact hre

private lemma hasCompactSupport_vert_slice {F : ℂ → ℂ} (hF : HasCompactSupport F) (x : ℝ) :
    HasCompactSupport (fun t : ℝ ↦ F ((x : ℂ) + (t : ℂ) * Complex.I)) := by
  obtain ⟨R, hR⟩ := hF.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
    fun t ht ↦ ?_
  have hmem : (x : ℂ) + (t : ℂ) * Complex.I ∈ Metric.closedBall (0 : ℂ) R :=
    hR (subset_tsupport F ht)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have him : ‖((x : ℂ) + (t : ℂ) * Complex.I).im‖ ≤ R :=
    (Complex.abs_im_le_norm _).trans hmem
  have him_eq : ((x : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
  rw [him_eq, Real.norm_eq_abs, abs_le] at him
  exact him

private lemma integrable_prod_complex {F : ℂ → ℂ} (hFc : Continuous F)
    (hFs : HasCompactSupport F) :
    Integrable (fun p : ℝ × ℝ ↦ F (p.1 + p.2 * Complex.I)) volume := by
  have h := (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr
    (hFc.integrable_of_hasCompactSupport hFs)
  simpa [Function.comp_def, Complex.measurableEquivRealProd_symm_apply,
    Complex.mk_eq_add_mul_I] using h

/-- Planar integration by parts along the first coordinate for punctured-plane test functions:
`∫ x, ∂₁ φ₁ x * φ₂ x = - ∫ x, φ₁ x * ∂₁ φ₂ x`. -/
theorem integral_cPartial1_mul_eq_neg (φ₁ φ₂ : PuncturedPlaneTestFun) :
    (∫ z : ℂ, cPartial1 φ₁ z * φ₂ z) =
      - ∫ z : ℂ, φ₁ z * cPartial1 φ₂ z := by
  have hp1 := integrable_prod_complex
    (φ₁.contDiff_cPartial1.continuous.mul φ₂.continuous) φ₂.hasCompactSupport'.mul_left
  have hp2 := integrable_prod_complex
    (φ₁.continuous.mul φ₂.contDiff_cPartial1.continuous) φ₁.hasCompactSupport'.mul_right
  dsimp only [Pi.mul_apply] at hp1 hp2
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp',
    ← Complex.volume_preserving_equiv_real_prod.symm.integral_comp']
  simp only [Complex.measurableEquivRealProd_symm_apply, Complex.mk_eq_add_mul_I]
  rw [Measure.volume_eq_prod, integral_prod_symm _ hp1, integral_prod_symm _ hp2, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  let u : ℝ → ℂ := fun x ↦ φ₁ ((x : ℂ) + (y : ℂ) * Complex.I)
  let v : ℝ → ℂ := fun x ↦ φ₂ ((x : ℂ) + (y : ℂ) * Complex.I)
  let u' : ℝ → ℂ := fun x ↦ cPartial1 φ₁ ((x : ℂ) + (y : ℂ) * Complex.I)
  let v' : ℝ → ℂ := fun x ↦ cPartial1 φ₂ ((x : ℂ) + (y : ℂ) * Complex.I)
  have hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x := fun x _ ↦ hasDerivAt_horiz_line φ₁ x y
  have hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x := fun x _ ↦ hasDerivAt_horiz_line φ₂ x y
  have hc : Continuous fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I := by fun_prop
  have hi1 : Integrable (u * v') volume :=
    ((φ₁.continuous.comp hc).mul
      (φ₂.contDiff_cPartial1.continuous.comp hc)).integrable_of_hasCompactSupport
      (hasCompactSupport_horiz_slice φ₁.hasCompactSupport' y).mul_right
  have hi2 : Integrable (u' * v) volume :=
    ((φ₁.contDiff_cPartial1.continuous.comp hc).mul
      (φ₂.continuous.comp hc)).integrable_of_hasCompactSupport
      (hasCompactSupport_horiz_slice φ₂.hasCompactSupport' y).mul_left
  have hi3 : Integrable (u * v) volume :=
    ((φ₁.continuous.comp hc).mul (φ₂.continuous.comp hc)).integrable_of_hasCompactSupport
      (hasCompactSupport_horiz_slice φ₁.hasCompactSupport' y).mul_right
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv hi1 hi2 hi3
  change ∫ x : ℝ, u' x * v x = - ∫ x : ℝ, u x * v' x
  rw [hibp, neg_neg]

/-- Planar integration by parts along the second coordinate for punctured-plane test functions:
`∫ x, ∂₂ φ₁ x * φ₂ x = - ∫ x, φ₁ x * ∂₂ φ₂ x`. -/
theorem integral_cPartial2_mul_eq_neg (φ₁ φ₂ : PuncturedPlaneTestFun) :
    (∫ z : ℂ, cPartial2 φ₁ z * φ₂ z) =
      - ∫ z : ℂ, φ₁ z * cPartial2 φ₂ z := by
  have hp1 := integrable_prod_complex
    (φ₁.contDiff_cPartial2.continuous.mul φ₂.continuous) φ₂.hasCompactSupport'.mul_left
  have hp2 := integrable_prod_complex
    (φ₁.continuous.mul φ₂.contDiff_cPartial2.continuous) φ₁.hasCompactSupport'.mul_right
  dsimp only [Pi.mul_apply] at hp1 hp2
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp',
    ← Complex.volume_preserving_equiv_real_prod.symm.integral_comp']
  simp only [Complex.measurableEquivRealProd_symm_apply, Complex.mk_eq_add_mul_I]
  rw [Measure.volume_eq_prod, integral_prod _ hp1, integral_prod _ hp2, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  let u : ℝ → ℂ := fun y ↦ φ₁ ((x : ℂ) + (y : ℂ) * Complex.I)
  let v : ℝ → ℂ := fun y ↦ φ₂ ((x : ℂ) + (y : ℂ) * Complex.I)
  let u' : ℝ → ℂ := fun y ↦ cPartial2 φ₁ ((x : ℂ) + (y : ℂ) * Complex.I)
  let v' : ℝ → ℂ := fun y ↦ cPartial2 φ₂ ((x : ℂ) + (y : ℂ) * Complex.I)
  have hu : ∀ y ∈ tsupport v, HasDerivAt u (u' y) y := fun y _ ↦ hasDerivAt_vert_line φ₁ x y
  have hv : ∀ y ∈ tsupport u, HasDerivAt v (v' y) y := fun y _ ↦ hasDerivAt_vert_line φ₂ x y
  have hc : Continuous fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I := by fun_prop
  have hi1 : Integrable (u * v') volume :=
    ((φ₁.continuous.comp hc).mul
      (φ₂.contDiff_cPartial2.continuous.comp hc)).integrable_of_hasCompactSupport
      (hasCompactSupport_vert_slice φ₁.hasCompactSupport' x).mul_right
  have hi2 : Integrable (u' * v) volume :=
    ((φ₁.contDiff_cPartial2.continuous.comp hc).mul
      (φ₂.continuous.comp hc)).integrable_of_hasCompactSupport
      (hasCompactSupport_vert_slice φ₂.hasCompactSupport' x).mul_left
  have hi3 : Integrable (u * v) volume :=
    ((φ₁.continuous.comp hc).mul (φ₂.continuous.comp hc)).integrable_of_hasCompactSupport
      (hasCompactSupport_vert_slice φ₁.hasCompactSupport' x).mul_right
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv hi1 hi2 hi3
  change ∫ y : ℝ, u' y * v y = - ∫ y : ℝ, u y * v' y
  rw [hibp, neg_neg]

private def conjTestFun (φ : PuncturedPlaneTestFun) : PuncturedPlaneTestFun where
  toFun z := star (φ z)
  contDiff' := Complex.conjCLE.contDiff.comp φ.contDiff'
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport'.isCompact
      fun z hz ↦ subset_tsupport (φ : ℂ → ℂ) ?_
    simpa [Function.mem_support] using hz
  zero_notMem_tsupport' := by
    have hsub : tsupport (fun z : ℂ ↦ star (φ z)) ⊆ tsupport (φ : ℂ → ℂ) :=
      closure_minimal
        (fun z hz ↦ subset_tsupport (φ : ℂ → ℂ) (by simpa [Function.mem_support] using hz))
        (isClosed_tsupport (f := (φ : ℂ → ℂ)))
    exact fun h ↦ φ.zero_notMem_tsupport' (hsub h)

private lemma cPartial1_conjTestFun (φ : PuncturedPlaneTestFun) (z : ℂ) :
    cPartial1 (conjTestFun φ) z = star (cPartial1 φ z) := by
  rw [cPartial1_def]
  exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_cPartial1_line (φ.differentiableAt (x := z)))).deriv

private lemma cPartial2_conjTestFun (φ : PuncturedPlaneTestFun) (z : ℂ) :
    cPartial2 (conjTestFun φ) z = star (cPartial2 φ z) := by
  rw [cPartial2_def]
  exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_cPartial2_line (φ.differentiableAt (x := z)))).deriv

/-- Formal symmetry of `mom1Op` on `PuncturedPlaneTestFun` with respect to `inner`:
`inner (mom1Op φ₁) φ₂ = inner φ₁ (mom1Op φ₂)`. -/
theorem symmetric_mom1Op (φ₁ φ₂ : PuncturedPlaneTestFun) :
    inner (mom1Op φ₁) φ₂ = inner φ₁ (mom1Op φ₂) := by
  have hstarI : star Complex.I = -Complex.I := by simp
  simp only [inner_def, mom1Op_apply, star_mul, star_neg, hstarI, neg_neg]
  have hconj (x : ℂ) : conjTestFun φ₁ x = star (φ₁ x) := rfl
  have h1 : (fun x : ℂ ↦ star (cPartial1 φ₁ x) * Complex.I * φ₂ x) =
      fun x : ℂ ↦ Complex.I * (cPartial1 (conjTestFun φ₁) x * φ₂ x) := by
    ext x; rw [cPartial1_conjTestFun]; ring
  have h2 : (fun x : ℂ ↦ star (φ₁ x) * (-Complex.I * cPartial1 φ₂ x)) =
      fun x : ℂ ↦ (-Complex.I) * (conjTestFun φ₁ x * cPartial1 φ₂ x) := by
    ext x; rw [hconj]; ring
  rw [h1, h2, integral_const_mul, integral_const_mul,
    integral_cPartial1_mul_eq_neg (conjTestFun φ₁) φ₂]
  ring

/-- Formal symmetry of `mom2Op` on `PuncturedPlaneTestFun` with respect to `inner`:
`inner (mom2Op φ₁) φ₂ = inner φ₁ (mom2Op φ₂)`. -/
theorem symmetric_mom2Op (φ₁ φ₂ : PuncturedPlaneTestFun) :
    inner (mom2Op φ₁) φ₂ = inner φ₁ (mom2Op φ₂) := by
  have hstarI : star Complex.I = -Complex.I := by simp
  simp only [inner_def, mom2Op_apply, star_mul, star_neg, hstarI, neg_neg]
  have hconj (x : ℂ) : conjTestFun φ₁ x = star (φ₁ x) := rfl
  have h1 : (fun x : ℂ ↦ star (cPartial2 φ₁ x) * Complex.I * φ₂ x) =
      fun x : ℂ ↦ Complex.I * (cPartial2 (conjTestFun φ₁) x * φ₂ x) := by
    ext x; rw [cPartial2_conjTestFun]; ring
  have h2 : (fun x : ℂ ↦ star (φ₁ x) * (-Complex.I * cPartial2 φ₂ x)) =
      fun x : ℂ ↦ (-Complex.I) * (conjTestFun φ₁ x * cPartial2 φ₂ x) := by
    ext x; rw [hconj]; ring
  rw [h1, h2, integral_const_mul, integral_const_mul,
    integral_cPartial2_mul_eq_neg (conjTestFun φ₁) φ₂]
  ring

/-! ### 3. ACIQ Differential Operators and Minimal-Coupling Factorization -/

protected theorem contDiffOn_invNormSqLin (a b : ℂ) :
    ContDiffOn ℝ ∞ (fun x : ℂ ↦ (a * (x.re : ℂ) + b * (x.im : ℂ)) / ((‖x‖ ^ 2 : ℝ) : ℂ))
      {0}ᶜ := by
  have hnum : ContDiffOn ℝ ∞ (fun x : ℂ ↦ a * (x.re : ℂ) + b * (x.im : ℂ)) {0}ᶜ :=
    (((contDiffOn_const (𝕜 := ℝ) (n := ∞)).mul
        (Complex.ofRealCLM.comp Complex.reCLM).contDiff.contDiffOn).add
      ((contDiffOn_const (𝕜 := ℝ) (n := ∞)).mul
        (Complex.ofRealCLM.comp Complex.imCLM).contDiff.contDiffOn))
  have hinv : ContDiffOn ℝ ∞ (fun x : ℂ ↦ (((‖x‖ ^ 2 : ℝ) : ℂ))⁻¹) {0}ᶜ := by
    convert Complex.ofRealCLM.contDiff.comp_contDiffOn
      (ContDiffOn.inv ((contDiff_norm_sq ℝ (E := ℂ) (n := ∞)).contDiffOn (s := {0}ᶜ))
        fun x hx ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)) using 1
    ext x; simp
  simpa only [div_eq_mul_inv] using hnum.mul hinv

/-- Multiplication operator on `PuncturedPlaneTestFun` by
`x ↦ (a * x.re + b * x.im) / ‖x‖²`. -/
def mulInvNormSqLinOp (a b : ℂ) : PuncturedPlaneTestFun →ₗ[ℂ] PuncturedPlaneTestFun :=
  mulSmoothOp
    (fun x : ℂ ↦ (a * (x.re : ℂ) + b * (x.im : ℂ)) / ((‖x‖ ^ 2 : ℝ) : ℂ))
    (PuncturedPlaneTestFun.contDiffOn_invNormSqLin a b)

@[simp]
theorem mulInvNormSqLinOp_apply (a b : ℂ) (φ : PuncturedPlaneTestFun) (x : ℂ) :
    mulInvNormSqLinOp a b φ x =
      ((a * (x.re : ℂ) + b * (x.im : ℂ)) / ((‖x‖ ^ 2 : ℝ) : ℂ)) * φ x := by
  rfl


end PuncturedPlaneTestFun

end PaperLib.AffineQuantization
