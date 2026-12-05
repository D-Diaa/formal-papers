module

public import PaperLib.Probability.StochasticProcess.ScaledFbm
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Cameron–Martin RKHS for Scaled Two-Sided and One-Sided Fractional Brownian Motion

Constructs the Cameron–Martin reproducing kernel Hilbert spaces `ScaledFbmRKHS D H` (on `ℝ`) and
`ScaledOneSidedFbmRKHS D H` (on `ℝ≥0`) for scaled fractional Brownian motion (`0 ≤ D`, `0 < H ≤ 1`),
reproducing area integrals, unitary time-reversal/time-shift symmetries, and the isometric embedding
and orthogonal restriction between one-sided and two-sided Cameron–Martin spaces:

1. **Operator Kernels & RKHS**: `scaledTwoSidedFbmOpKernel`, `scaledOneSidedFbmOpKernel`,
   `ScaledFbmParameters`, `ScaledFbmRKHS`, `ScaledOneSidedFbmRKHS`, `scaledFbmKer`,
   `scaledOneSidedFbmKer`, and failure of positive semidefiniteness at `H = 2`.
2. **Area Kernels & Exact Inner Products**: `scaledFbmAreaKer`, `scaledOneSidedFbmAreaKer`,
   `inner_scaledFbmAreaKer_scaledFbmKer`, `inner_scaledFbmAreaKer_self`, and their one-sided
   counterparts.
3. **Unitary Symmetries & One-Sided Embedding**: `scaledFbmRevIso`, `scaledFbmShiftIso`,
   `scaledOneSidedToTwoSidedRKHS`, and `scaledTwoSidedToOneSidedRKHS`.

## Main declarations

* `ProbabilityTheory.scaledTwoSidedFbmOpKernel`, `ProbabilityTheory.scaledOneSidedFbmOpKernel`,
  `ProbabilityTheory.posSemidef_scaledTwoSidedFbmOpKernel`,
  `ProbabilityTheory.posSemidef_scaledOneSidedFbmOpKernel`,
  `ProbabilityTheory.not_posSemidef_scaledTwoSidedFbmOpKernel_two`.
* `ProbabilityTheory.ScaledFbmParameters`, `ProbabilityTheory.scaledFbmParametersHalf`,
  `ProbabilityTheory.ScaledFbmRKHS`, `ProbabilityTheory.ScaledOneSidedFbmRKHS`.
* `ProbabilityTheory.scaledFbmKer`, `ProbabilityTheory.scaledOneSidedFbmKer`,
  `ProbabilityTheory.scaledFbmAreaKer`, `ProbabilityTheory.scaledOneSidedFbmAreaKer`,
  `ProbabilityTheory.continuous_scaledFbmKer`, `ProbabilityTheory.continuous_of_mem_scaledFbmRKHS`,
  `ProbabilityTheory.scaledFbmRKHS_apply_zero`, `ProbabilityTheory.scaledFbmKer_ne_zero`,
  `ProbabilityTheory.inner_scaledFbmAreaKer_scaledFbmKer`,
  `ProbabilityTheory.inner_scaledFbmAreaKer_self`,
  `ProbabilityTheory.inner_scaledOneSidedFbmAreaKer_scaledOneSidedFbmKer`,
  `ProbabilityTheory.inner_scaledOneSidedFbmAreaKer_self`.
* `ProbabilityTheory.scaledFbmRevIso`, `ProbabilityTheory.scaledFbmShiftIso`,
  `ProbabilityTheory.scaledOneSidedToTwoSidedRKHS`,
  `ProbabilityTheory.scaledTwoSidedToOneSidedRKHS`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Operator kernels, Cameron–Martin RKHS, and reproducing kernels -/

section ScaledFbmRKHSDef

/-- Operator-valued covariance kernel on `ℝ` associated with `scaledTwoSidedFbmCov D H`. -/
@[expose] noncomputable def scaledTwoSidedFbmOpKernel (D H : ℝ) : Matrix ℝ ℝ (ℝ →L[ℝ] ℝ) :=
  Matrix.of fun s t : ℝ ↦ ContinuousLinearMap.mul ℝ ℝ (scaledTwoSidedFbmCov D H s t)

/-- Operator-valued covariance kernel on `ℝ≥0` associated with `scaledOneSidedFbmCov D H`. -/
@[expose] noncomputable def scaledOneSidedFbmOpKernel (D H : ℝ) : Matrix ℝ≥0 ℝ≥0 (ℝ →L[ℝ] ℝ) :=
  Matrix.of fun s t : ℝ≥0 ↦ ContinuousLinearMap.mul ℝ ℝ (scaledOneSidedFbmCov D H s t)

/-- Definitional expansion of `scaledTwoSidedFbmOpKernel`. -/
theorem scaledTwoSidedFbmOpKernel_def (D H : ℝ) :
    scaledTwoSidedFbmOpKernel D H =
      Matrix.of fun s t : ℝ ↦ ContinuousLinearMap.mul ℝ ℝ (scaledTwoSidedFbmCov D H s t) := rfl

/-- Pointwise evaluation of `scaledTwoSidedFbmOpKernel`. -/
@[simp] theorem scaledTwoSidedFbmOpKernel_apply (D H s t x : ℝ) :
    scaledTwoSidedFbmOpKernel D H s t x = scaledTwoSidedFbmCov D H s t * x := rfl

/-- Definitional expansion of `scaledOneSidedFbmOpKernel`. -/
theorem scaledOneSidedFbmOpKernel_def (D H : ℝ) :
    scaledOneSidedFbmOpKernel D H =
      Matrix.of fun s t : ℝ≥0 ↦ ContinuousLinearMap.mul ℝ ℝ (scaledOneSidedFbmCov D H s t) := rfl

/-- Pointwise evaluation of `scaledOneSidedFbmOpKernel`. -/
@[simp] theorem scaledOneSidedFbmOpKernel_apply (D H : ℝ) (s t : ℝ≥0) (x : ℝ) :
    scaledOneSidedFbmOpKernel D H s t x = scaledOneSidedFbmCov D H s t * x := rfl

private lemma opKernel_eq {α : Type*} (K : α → α → ℝ) :
    Matrix.of (fun s t : α ↦ ContinuousLinearMap.mul ℝ ℝ (K s t)) =
      TauCeti.positiveDefiniteKernelOperator K :=
  Matrix.ext fun s t ↦ ContinuousLinearMap.ext fun x ↦ by
    simp [TauCeti.positiveDefiniteKernelOperator_apply]

private lemma matrixPosSemidef_of_isCovarianceKernel {α : Type*} {K : α → α → ℝ}
    (hK : IsCovarianceKernel K) : Matrix.PosSemidef K := by
  refine ⟨Matrix.IsHermitian.ext fun s t ↦ by simpa using hK.symm t s, fun x ↦ ?_⟩
  let I : Finset α := x.support
  rw [show (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * K i j * xj) =
      star (fun i : I ↦ x i) ⬝ᵥ ((Matrix.of fun i j : I ↦ K i j) *ᵥ (fun i : I ↦ x i)) from by
    change (∑ i ∈ I, ∑ j ∈ I, star (x i) * K i j * x j) = _
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial]
    rw [← Finset.sum_coe_sort I]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_coe_sort I, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
  exact (hK I).dotProduct_mulVec_nonneg (fun i : I ↦ x i)

private lemma matrixPosSemidef_of_opKernel {α : Type*} {K : α → α → ℝ}
    (hOp : (Matrix.of fun s t : α ↦ ContinuousLinearMap.mul ℝ ℝ (K s t)).PosSemidef) :
    Matrix.PosSemidef K := by
  rw [opKernel_eq] at hOp
  obtain ⟨hHerm, hquad⟩ := (RKHS.posSemidef_iff_re_sum_kernel').mp hOp
  have hsymm : ∀ s t : α, K t s = K s t := fun s t ↦ by
    have hst := congrArg (fun T : ℝ →L[ℝ] ℝ ↦ ⟪T 1, (1 : ℝ)⟫) (hHerm.apply s t)
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left] at hst
    simpa [TauCeti.positiveDefiniteKernelOperator_apply] using hst
  exact ⟨Matrix.IsHermitian.ext fun s t ↦ by simpa using hsymm s t, fun x ↦ by
    simpa [TauCeti.positiveDefiniteKernelOperator_apply, RCLike.inner_apply, conj_trivial,
      hsymm, mul_comm, mul_left_comm, mul_assoc] using hquad x⟩

private lemma posSemidef_opKernel_of_isCovarianceKernel {α : Type*} {K : α → α → ℝ}
    (hK : IsCovarianceKernel K) :
    (Matrix.of fun s t : α ↦ ContinuousLinearMap.mul ℝ ℝ (K s t)).PosSemidef :=
  opKernel_eq K ▸
    TauCeti.posSemidef_positiveDefiniteKernelOperator (matrixPosSemidef_of_isCovarianceKernel hK)

/-- Positive semidefiniteness of `scaledTwoSidedFbmOpKernel D H` (`0 ≤ D`, `0 < H ≤ 1`). -/
theorem posSemidef_scaledTwoSidedFbmOpKernel {D H : ℝ} (hD : 0 ≤ D) (hH0 : 0 < H)
    (hH1 : H ≤ 1) : (scaledTwoSidedFbmOpKernel D H).PosSemidef :=
  posSemidef_opKernel_of_isCovarianceKernel (isCovarianceKernel_scaledTwoSidedFbmCov hD hH0 hH1)

/-- Positive semidefiniteness of `scaledOneSidedFbmOpKernel D H` (`0 ≤ D`, `0 < H ≤ 1`). -/
theorem posSemidef_scaledOneSidedFbmOpKernel {D H : ℝ} (hD : 0 ≤ D) (hH0 : 0 < H)
    (hH1 : H ≤ 1) : (scaledOneSidedFbmOpKernel D H).PosSemidef :=
  posSemidef_opKernel_of_isCovarianceKernel (isCovarianceKernel_scaledOneSidedFbmCov hD hH0 hH1)

/-- Sharpness failure at `H = 2`: `scaledTwoSidedFbmOpKernel D 2` is not positive semidefinite
for `0 < D`. -/
theorem not_posSemidef_scaledTwoSidedFbmOpKernel_two {D : ℝ} (hD : 0 < D) :
    ¬ (scaledTwoSidedFbmOpKernel D 2).PosSemidef := fun hOp ↦
  not_isCovarianceKernel_scaledTwoSidedFbmCov_two hD fun I ↦ by
    let hM := matrixPosSemidef_of_opKernel hOp
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.IsHermitian.ext fun i j ↦ by
        simpa using (hM.isHermitian.apply j.1 i.1).symm) fun c ↦ ?_
    let x : ℝ →₀ ℝ := Finsupp.onFinset I (fun t ↦ if ht : t ∈ I then c ⟨t, ht⟩ else 0)
      fun t ht ↦ by simp only [ne_eq, dite_eq_right_iff, not_forall] at ht; exact ht.1
    have hx := hM.2 x
    rw [show (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * scaledTwoSidedFbmCov D 2 i j * xj) =
        star c ⬝ᵥ ((Matrix.of fun i j : I ↦ scaledTwoSidedFbmCov D 2 i.1 j.1) *ᵥ c) from by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
        Finset.mul_sum, Finsupp.sum]
      rw [Finset.sum_subset (Finsupp.support_onFinset_subset) (fun t _ ht ↦ by
        have h0 : x t = 0 := Finsupp.notMem_support_iff.mp ht
        rw [h0]; simp), ← Finset.sum_coe_sort I]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_subset (Finsupp.support_onFinset_subset) (fun t _ ht ↦ by
        have h0 : x t = 0 := Finsupp.notMem_support_iff.mp ht
        rw [h0]; simp), ← Finset.sum_coe_sort I]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [x, i.2, j.2]; ring] at hx
    exact hx

/-- `Fact` instance synthesizing `(scaledTwoSidedFbmOpKernel D H).PosSemidef`. -/
instance instFactPosSemidefScaledTwoSidedFbmOpKernel (D H : ℝ) [Fact (0 ≤ D)] [Fact (0 < H)]
    [Fact (H ≤ 1)] : Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef :=
  ⟨posSemidef_scaledTwoSidedFbmOpKernel Fact.out Fact.out Fact.out⟩

/-- `Fact` instance synthesizing `(scaledOneSidedFbmOpKernel D H).PosSemidef`. -/
instance instFactPosSemidefScaledOneSidedFbmOpKernel (D H : ℝ) [Fact (0 ≤ D)] [Fact (0 < H)]
    [Fact (H ≤ 1)] : Fact (scaledOneSidedFbmOpKernel D H).PosSemidef :=
  ⟨posSemidef_scaledOneSidedFbmOpKernel Fact.out Fact.out Fact.out⟩

/-- Bundled parameter pair `(D, H)` with `0 ≤ D` and `0 < H ≤ 1`. -/
structure ScaledFbmParameters where
  /-- Diffusion scale parameter `D ≥ 0`. -/ D : ℝ
  /-- Hurst exponent `H ∈ (0, 1]`. -/ H : ℝ
  /-- Nonnegativity of `D`. -/ hD : 0 ≤ D
  /-- Positivity of `H`. -/ hH0 : 0 < H
  /-- Upper bound `H ≤ 1`. -/ hH1 : H ≤ 1

/-- Standard Brownian parameter witness `(D = 1 / 2, H = 1 / 2)` in `ScaledFbmParameters`. -/
noncomputable def scaledFbmParametersHalf : ScaledFbmParameters where
  D := 1 / 2
  H := 1 / 2
  hD := by norm_num
  hH0 := by norm_num
  hH1 := by norm_num

/-- `Fact (0 ≤ p.D)` instance for `p : ScaledFbmParameters`. -/
instance instFactNonnegDScaledFbmParameters (p : ScaledFbmParameters) : Fact (0 ≤ p.D) := ⟨p.hD⟩

/-- `Fact (0 < p.H)` instance for `p : ScaledFbmParameters`. -/
instance instFactPosHScaledFbmParameters (p : ScaledFbmParameters) : Fact (0 < p.H) := ⟨p.hH0⟩

/-- `Fact (p.H ≤ 1)` instance for `p : ScaledFbmParameters`. -/
instance instFactLeOneHScaledFbmParameters (p : ScaledFbmParameters) : Fact (p.H ≤ 1) := ⟨p.hH1⟩

/-- The **Cameron–Martin reproducing kernel Hilbert space** of scaled two-sided fBM on `ℝ`. -/
noncomputable abbrev ScaledFbmRKHS (D H : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :=
  RKHS.OfKernel (scaledTwoSidedFbmOpKernel D H)

/-- The **Cameron–Martin reproducing kernel Hilbert space** of scaled one-sided fBM on `ℝ≥0`. -/
noncomputable abbrev ScaledOneSidedFbmRKHS (D H : ℝ)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] :=
  RKHS.OfKernel (scaledOneSidedFbmOpKernel D H)

/-- Reproducing kernel element `K(·, t) ∈ ScaledFbmRKHS D H` at time `t : ℝ`. -/
@[expose] noncomputable def scaledFbmKer (D H : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] (t : ℝ) : ScaledFbmRKHS D H :=
  RKHS.kerFun (ScaledFbmRKHS D H) t 1

/-- Reproducing kernel element `K(·, t) ∈ ScaledOneSidedFbmRKHS D H` at time `t : ℝ≥0`. -/
@[expose] noncomputable def scaledOneSidedFbmKer (D H : ℝ)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] (t : ℝ≥0) : ScaledOneSidedFbmRKHS D H :=
  RKHS.kerFun (ScaledOneSidedFbmRKHS D H) t 1

/-- Definitional expansion of `scaledFbmKer`. -/
theorem scaledFbmKer_def (D H : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] (t : ℝ) :
    scaledFbmKer D H t = RKHS.kerFun (ScaledFbmRKHS D H) t 1 := rfl

/-- Pointwise evaluation of `scaledFbmKer D H t` at `s : ℝ`. -/
@[simp] theorem scaledFbmKer_apply (D H : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (s t : ℝ) : (scaledFbmKer D H t) s = scaledTwoSidedFbmCov D H s t := by
  rw [scaledFbmKer, RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel]; simp

/-- Left reproducing property of `scaledFbmKer D H t`: `⟪scaledFbmKer D H t, f⟫ = f t`. -/
@[simp] theorem scaledFbmKer_inner (D H : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (t : ℝ) (f : ScaledFbmRKHS D H) : ⟪scaledFbmKer D H t, f⟫ = f t := by
  rw [scaledFbmKer, RKHS.kerFun_inner]; simp

/-- Right reproducing property of `scaledFbmKer D H t`: `⟪f, scaledFbmKer D H t⟫ = f t`. -/
@[simp] theorem inner_scaledFbmKer (D H : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (t : ℝ) (f : ScaledFbmRKHS D H) : ⟪f, scaledFbmKer D H t⟫ = f t := by
  rw [scaledFbmKer, RKHS.inner_kerFun]; simp

/-- Inner product of two reproducing kernel elements in `ScaledFbmRKHS D H`. -/
theorem inner_scaledFbmKer_scaledFbmKer (D H : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] (s t : ℝ) :
    ⟪scaledFbmKer D H s, scaledFbmKer D H t⟫ = scaledTwoSidedFbmCov D H s t := by
  simp [scaledTwoSidedFbmCov_symm]

/-- At `t = 0`, `scaledFbmKer D H 0 = 0` whenever `H ≠ 0`. -/
@[simp] theorem scaledFbmKer_zero (D : ℝ) {H : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] (hH : H ≠ 0) :
    scaledFbmKer D H 0 = 0 := by ext s; simp [hH]

/-- Squared norm of `scaledFbmKer D H t` (`H ≠ 0`). -/
theorem norm_scaledFbmKer_sq (D : ℝ) {H : ℝ} [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : H ≠ 0) (t : ℝ) : ‖scaledFbmKer D H t‖ ^ 2 = 2 * D * |t| ^ (2 * H) := by
  rw [← real_inner_self_eq_norm_sq, inner_scaledFbmKer_scaledFbmKer,
    scaledTwoSidedFbmCov_self D hH]

/-- Squared distance between `scaledFbmKer D H s` and `scaledFbmKer D H t` (`H ≠ 0`). -/
theorem norm_scaledFbmKer_sub_sq (D : ℝ) {H : ℝ} [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : H ≠ 0) (s t : ℝ) :
    ‖scaledFbmKer D H s - scaledFbmKer D H t‖ ^ 2 = 2 * D * |t - s| ^ (2 * H) := by
  rw [norm_sub_sq_real, norm_scaledFbmKer_sq D hH s, norm_scaledFbmKer_sq D hH t,
    inner_scaledFbmKer_scaledFbmKer, scaledTwoSidedFbmCov_apply]; ring

/-- Non-degeneracy witness: `scaledFbmKer D H t ≠ 0` whenever `0 < D`, `H ≠ 0`, and `t ≠ 0`. -/
theorem scaledFbmKer_ne_zero {D H t : ℝ} [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH : H ≠ 0) (ht : t ≠ 0) : scaledFbmKer D H t ≠ 0 := by
  intro h0
  have hsq := norm_scaledFbmKer_sq D hH t
  rw [h0, norm_zero, sq, mul_zero] at hsq
  have hpos : 0 < 2 * D * |t| ^ (2 * H) :=
    mul_pos (mul_pos two_pos hD) (Real.rpow_pos_of_pos (abs_pos.mpr ht) _)
  linarith

/-- Definitional expansion of `scaledOneSidedFbmKer`. -/
theorem scaledOneSidedFbmKer_def (D H : ℝ) [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    (t : ℝ≥0) : scaledOneSidedFbmKer D H t = RKHS.kerFun (ScaledOneSidedFbmRKHS D H) t 1 := rfl

/-- Pointwise evaluation of `scaledOneSidedFbmKer D H t` at `s : ℝ≥0`. -/
@[simp] theorem scaledOneSidedFbmKer_apply (D H : ℝ)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] (s t : ℝ≥0) :
    (scaledOneSidedFbmKer D H t) s = scaledOneSidedFbmCov D H s t := by
  rw [scaledOneSidedFbmKer, RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel]; simp

/-- Left reproducing property of `scaledOneSidedFbmKer D H t`. -/
@[simp] theorem scaledOneSidedFbmKer_inner (D H : ℝ)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] (t : ℝ≥0)
    (f : ScaledOneSidedFbmRKHS D H) : ⟪scaledOneSidedFbmKer D H t, f⟫ = f t := by
  rw [scaledOneSidedFbmKer, RKHS.kerFun_inner]; simp

/-- Right reproducing property of `scaledOneSidedFbmKer D H t`. -/
@[simp] theorem inner_scaledOneSidedFbmKer (D H : ℝ)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] (t : ℝ≥0)
    (f : ScaledOneSidedFbmRKHS D H) : ⟪f, scaledOneSidedFbmKer D H t⟫ = f t := by
  rw [scaledOneSidedFbmKer, RKHS.inner_kerFun]; simp

/-- Inner product of two reproducing kernel elements in `ScaledOneSidedFbmRKHS D H`. -/
theorem inner_scaledOneSidedFbmKer_scaledOneSidedFbmKer (D H : ℝ)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] (s t : ℝ≥0) :
    ⟪scaledOneSidedFbmKer D H s, scaledOneSidedFbmKer D H t⟫ = scaledOneSidedFbmCov D H s t := by
  simp [scaledOneSidedFbmCov_symm]

/-- At `t = 0`, `scaledOneSidedFbmKer D H 0 = 0` whenever `H ≠ 0`. -/
@[simp] theorem scaledOneSidedFbmKer_zero (D : ℝ) {H : ℝ}
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] (hH : H ≠ 0) :
    scaledOneSidedFbmKer D H 0 = 0 := by ext s; simp [hH]

/-- Squared norm of `scaledOneSidedFbmKer D H t` (`H ≠ 0`). -/
theorem norm_scaledOneSidedFbmKer_sq (D : ℝ) {H : ℝ}
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] (hH : H ≠ 0) (t : ℝ≥0) :
    ‖scaledOneSidedFbmKer D H t‖ ^ 2 = 2 * D * (t : ℝ) ^ (2 * H) := by
  rw [← real_inner_self_eq_norm_sq, inner_scaledOneSidedFbmKer_scaledOneSidedFbmKer,
    scaledOneSidedFbmCov_self D hH]

/-- Squared distance between `scaledOneSidedFbmKer D H s` and `scaledOneSidedFbmKer D H t`. -/
theorem norm_scaledOneSidedFbmKer_sub_sq (D : ℝ) {H : ℝ}
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] (hH : H ≠ 0) (s t : ℝ≥0) :
    ‖scaledOneSidedFbmKer D H s - scaledOneSidedFbmKer D H t‖ ^ 2 =
      2 * D * |(t : ℝ) - (s : ℝ)| ^ (2 * H) := by
  rw [norm_sub_sq_real, norm_scaledOneSidedFbmKer_sq D hH s,
    norm_scaledOneSidedFbmKer_sq D hH t, inner_scaledOneSidedFbmKer_scaledOneSidedFbmKer,
    scaledOneSidedFbmCov_apply]; ring

/-- Continuity of the kernel map `t ↦ scaledFbmKer D H t` for `0 < H`. -/
theorem continuous_scaledFbmKer {D H : ℝ} [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : 0 < H) : Continuous (scaledFbmKer D H) := by
  rw [continuous_iff_continuousAt]; intro s
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h2H : 0 < 2 * H := by positivity
  have hsub : Tendsto (fun t : ℝ ↦ s - t) (𝓝 s) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := s)).sub (tendsto_id : Tendsto id (𝓝 s) (𝓝 s))
  have hsq : Tendsto (fun t : ℝ ↦ ‖scaledFbmKer D H t - scaledFbmKer D H s‖ ^ 2)
      (𝓝 s) (𝓝 0) := by
    simp_rw [norm_scaledFbmKer_sub_sq D hH.ne']
    simpa [abs_zero, Real.zero_rpow h2H.ne'] using Tendsto.const_mul (2 * D)
      ((Real.continuous_rpow_const h2H.le).continuousAt.tendsto.comp
        (continuous_abs.continuousAt.tendsto.comp hsub))
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

/-- Continuity of the one-sided kernel map `t ↦ scaledOneSidedFbmKer D H t` for `0 < H`. -/
theorem continuous_scaledOneSidedFbmKer {D H : ℝ}
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] (hH : 0 < H) :
    Continuous (scaledOneSidedFbmKer D H) := by
  rw [continuous_iff_continuousAt]; intro s
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h2H : 0 < 2 * H := by positivity
  have hsub : Tendsto (fun t : ℝ≥0 ↦ (s : ℝ) - (t : ℝ)) (𝓝 s) (𝓝 0) := by
    have ht := NNReal.continuous_coe.continuousAt (x := s)
    simpa using (tendsto_const_nhds (x := (s : ℝ))).sub ht.tendsto
  have hsq : Tendsto
      (fun t : ℝ≥0 ↦ ‖scaledOneSidedFbmKer D H t - scaledOneSidedFbmKer D H s‖ ^ 2)
      (𝓝 s) (𝓝 0) := by
    simp_rw [norm_scaledOneSidedFbmKer_sub_sq D hH.ne']
    simpa [abs_zero, Real.zero_rpow h2H.ne'] using Tendsto.const_mul (2 * D)
      ((Real.continuous_rpow_const h2H.le).continuousAt.tendsto.comp
        (continuous_abs.continuousAt.tendsto.comp hsub))
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

/-- Every element `f : ScaledFbmRKHS D H` (`0 < H`) is a continuous function `ℝ → ℝ`. -/
theorem continuous_of_mem_scaledFbmRKHS {D H : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : 0 < H) (f : ScaledFbmRKHS D H) : Continuous f := by
  refine RKHS.continuous_of_continuous_kernel ?_ f
  rw [RKHS.OfKernel.kernel_ofKernel]
  exact (ContinuousLinearMap.mul ℝ ℝ).continuous.comp (continuous_scaledTwoSidedFbmCov D hH)

/-- Every element `f : ScaledOneSidedFbmRKHS D H` (`0 < H`) is continuous on `ℝ≥0`. -/
theorem continuous_of_mem_scaledOneSidedFbmRKHS {D H : ℝ}
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    (hH : 0 < H) (f : ScaledOneSidedFbmRKHS D H) : Continuous f := by
  refine RKHS.continuous_of_continuous_kernel ?_ f
  rw [RKHS.OfKernel.kernel_ofKernel]
  exact (ContinuousLinearMap.mul ℝ ℝ).continuous.comp (continuous_scaledOneSidedFbmCov D hH)

/-- Every element `f : ScaledFbmRKHS D H` (`H ≠ 0`) vanishes at the origin: `f 0 = 0`. -/
@[simp] theorem scaledFbmRKHS_apply_zero {D H : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] (hH : H ≠ 0) (f : ScaledFbmRKHS D H) :
    f 0 = 0 := by
  rw [← scaledFbmKer_inner D H 0 f, scaledFbmKer_zero D hH, inner_zero_left]

/-- Every element `f : ScaledOneSidedFbmRKHS D H` (`H ≠ 0`) vanishes at `0`. -/
@[simp] theorem scaledOneSidedFbmRKHS_apply_zero {D H : ℝ}
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] (hH : H ≠ 0)
    (f : ScaledOneSidedFbmRKHS D H) : f 0 = 0 := by
  rw [← scaledOneSidedFbmKer_inner D H 0 f, scaledOneSidedFbmKer_zero D hH, inner_zero_left]

end ScaledFbmRKHSDef

/-! ### Area kernels and exact Bochner inner products -/

section ScaledFbmAreaKernels

/-- Bochner area integral element `∫ t in a..b, scaledFbmKer D H t` in `ScaledFbmRKHS D H`. -/
@[expose] noncomputable def scaledFbmAreaKer (D H : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] (a b : ℝ) : ScaledFbmRKHS D H :=
  ∫ t in a..b, scaledFbmKer D H t

/-- Bochner area integral element in `ScaledOneSidedFbmRKHS D H`. -/
@[expose] noncomputable def scaledOneSidedFbmAreaKer (D H : ℝ)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] (a b : ℝ≥0) :
    ScaledOneSidedFbmRKHS D H :=
  ∫ t in (a : ℝ)..(b : ℝ), scaledOneSidedFbmKer D H t.toNNReal

/-- Definitional expansion of `scaledFbmAreaKer`. -/
theorem scaledFbmAreaKer_def (D H : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (a b : ℝ) : scaledFbmAreaKer D H a b = ∫ t in a..b, scaledFbmKer D H t := rfl

/-- Antisymmetry of `scaledFbmAreaKer` under swapping integration endpoints. -/
theorem scaledFbmAreaKer_symm (D H : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (a b : ℝ) : scaledFbmAreaKer D H b a = -scaledFbmAreaKer D H a b :=
  intervalIntegral.integral_symm a b

/-- Vanishing of `scaledFbmAreaKer` on degenerate intervals `a..a`. -/
@[simp] theorem scaledFbmAreaKer_self (D H : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] (a : ℝ) :
    scaledFbmAreaKer D H a a = 0 := intervalIntegral.integral_same

/-- Inner product of `scaledFbmAreaKer D H a b` with `f : ScaledFbmRKHS D H` (`0 < H`). -/
theorem inner_scaledFbmAreaKer_left {D H : ℝ} [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : 0 < H) (a b : ℝ) (f : ScaledFbmRKHS D H) :
    ⟪scaledFbmAreaKer D H a b, f⟫ = ∫ t in a..b, f t := by
  rw [scaledFbmAreaKer, real_inner_comm]
  change (innerSL ℝ f) (∫ t in a..b, scaledFbmKer D H t) = ∫ t in a..b, f t
  rw [← (innerSL ℝ f).intervalIntegral_comp_comm
    (continuous_scaledFbmKer hH).continuousOn.intervalIntegrable]
  exact intervalIntegral.integral_congr fun t _ ↦ by simp

/-- Inner product of `f : ScaledFbmRKHS D H` with `scaledFbmAreaKer D H a b` (`0 < H`). -/
theorem inner_scaledFbmAreaKer_right {D H : ℝ} [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : 0 < H) (a b : ℝ) (f : ScaledFbmRKHS D H) :
    ⟪f, scaledFbmAreaKer D H a b⟫ = ∫ t in a..b, f t := by
  rw [real_inner_comm, inner_scaledFbmAreaKer_left hH]

/-- Pointwise evaluation `(scaledFbmAreaKer D H a b) x = ∫ t in a..b, scaledTwoSidedFbmCov D H x t`.
-/
@[simp]
theorem scaledFbmAreaKer_apply {D H : ℝ} [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : 0 < H) (a b x : ℝ) :
    (scaledFbmAreaKer D H a b) x = ∫ t in a..b, scaledTwoSidedFbmCov D H x t := by
  rw [← scaledFbmKer_inner D H x, inner_scaledFbmAreaKer_right hH]
  simp [scaledTwoSidedFbmCov_symm]

/-- Definitional expansion of `scaledOneSidedFbmAreaKer`. -/
theorem scaledOneSidedFbmAreaKer_def (D H : ℝ) [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    (a b : ℝ≥0) :
    scaledOneSidedFbmAreaKer D H a b =
      ∫ t in (a : ℝ)..(b : ℝ), scaledOneSidedFbmKer D H t.toNNReal := rfl

/-- Antisymmetry of `scaledOneSidedFbmAreaKer`. -/
theorem scaledOneSidedFbmAreaKer_symm (D H : ℝ) [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    (a b : ℝ≥0) : scaledOneSidedFbmAreaKer D H b a = -scaledOneSidedFbmAreaKer D H a b :=
  intervalIntegral.integral_symm (a : ℝ) (b : ℝ)

/-- Vanishing of `scaledOneSidedFbmAreaKer` on degenerate intervals `a..a`. -/
@[simp] theorem scaledOneSidedFbmAreaKer_self (D H : ℝ)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] (a : ℝ≥0) :
    scaledOneSidedFbmAreaKer D H a a = 0 := intervalIntegral.integral_same

/-- Inner product of `scaledOneSidedFbmAreaKer D H a b` with `g : ScaledOneSidedFbmRKHS D H`
(`0 < H`). -/
theorem inner_scaledOneSidedFbmAreaKer_left {D H : ℝ}
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] (hH : 0 < H) (a b : ℝ≥0)
    (g : ScaledOneSidedFbmRKHS D H) :
    ⟪scaledOneSidedFbmAreaKer D H a b, g⟫ = ∫ t in (a : ℝ)..(b : ℝ), g t.toNNReal := by
  rw [scaledOneSidedFbmAreaKer, real_inner_comm]
  change (innerSL ℝ g) (∫ t in (a : ℝ)..(b : ℝ), scaledOneSidedFbmKer D H t.toNNReal) = _
  rw [← (innerSL ℝ g).intervalIntegral_comp_comm
    (f := fun t : ℝ ↦ scaledOneSidedFbmKer D H t.toNNReal)
    ((continuous_scaledOneSidedFbmKer hH).comp
      continuous_real_toNNReal).continuousOn.intervalIntegrable]
  exact intervalIntegral.integral_congr fun t _ ↦ by simp

/-- Inner product of `g : ScaledOneSidedFbmRKHS D H` with `scaledOneSidedFbmAreaKer D H a b`. -/
theorem inner_scaledOneSidedFbmAreaKer_right {D H : ℝ}
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] (hH : 0 < H) (a b : ℝ≥0)
    (g : ScaledOneSidedFbmRKHS D H) :
    ⟪g, scaledOneSidedFbmAreaKer D H a b⟫ = ∫ t in (a : ℝ)..(b : ℝ), g t.toNNReal := by
  rw [real_inner_comm, inner_scaledOneSidedFbmAreaKer_left hH]

/-- Pointwise evaluation `(scaledOneSidedFbmAreaKer D H a b) x` for `0 < H`. -/
@[simp]
theorem scaledOneSidedFbmAreaKer_apply {D H : ℝ}
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] (hH : 0 < H) (a b x : ℝ≥0) :
    (scaledOneSidedFbmAreaKer D H a b) x =
      ∫ t in (a : ℝ)..(b : ℝ), scaledOneSidedFbmCov D H x t.toNNReal := by
  rw [← scaledOneSidedFbmKer_inner D H x, inner_scaledOneSidedFbmAreaKer_right hH]
  simp [scaledOneSidedFbmCov_symm]

private lemma intervalIntegrable_abs_sub_rpow (c : ℝ) {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ |c - s| ^ r) volume a b :=
  (by fun_prop (disch := exact hr) :
    Continuous fun s : ℝ ↦ |c - s| ^ r).continuousOn.intervalIntegrable

private lemma integral_rpow_zero_to {r : ℝ} (hr : -1 < r) (b : ℝ) :
    ∫ s in (0 : ℝ)..b, s ^ r = b ^ (r + 1) / (r + 1) := by
  rw [integral_rpow (Or.inl hr), Real.zero_rpow (by linarith), sub_zero]

private lemma rpow_one_add (T r : ℝ) (hT : 0 ≤ T) (hr : 0 < r) : T * T ^ r = T ^ (r + 1) := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · simp [Real.zero_rpow (by positivity : r + 1 ≠ 0)]
  · calc T * T ^ r = T ^ (1 : ℝ) * T ^ r := by rw [Real.rpow_one]
      _ = T ^ (1 + r) := (Real.rpow_add hT_pos 1 r).symm
      _ = T ^ (r + 1) := by ring_nf

private lemma inner_scaledFbmAreaKer_scaledFbmKer_of_le {D H : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : 0 < H) {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ⟪scaledFbmAreaKer D H 0 T, scaledFbmKer D H t⟫ =
      D * ((T ^ (2 * H + 1) - t ^ (2 * H + 1) - (T - t) ^ (2 * H + 1)) / (2 * H + 1) +
        T * t ^ (2 * H)) := by
  have h2H1_gt : -1 < 2 * H := by linarith
  have h2H_nn : 0 ≤ 2 * H := by positivity
  rw [inner_scaledFbmAreaKer_left hH]; simp_rw [scaledFbmKer_apply, scaledTwoSidedFbmCov_apply]
  rw [intervalIntegral.integral_const_mul]; congr 1
  have hi1 : IntervalIntegrable (fun s : ℝ ↦ |s| ^ (2 * H)) volume 0 T := by
    simpa only [zero_sub, abs_neg] using intervalIntegrable_abs_sub_rpow 0 h2H_nn 0 T
  have hi3_0t := intervalIntegrable_abs_sub_rpow t h2H_nn 0 t
  have hi3_tT := intervalIntegrable_abs_sub_rpow t h2H_nn t T
  rw [intervalIntegral.integral_sub (hi1.add intervalIntegrable_const) (hi3_0t.trans hi3_tT),
    intervalIntegral.integral_add hi1 intervalIntegrable_const,
    ← intervalIntegral.integral_add_adjacent_intervals hi3_0t hi3_tT,
    show ∫ s in (0 : ℝ)..T, |s| ^ (2 * H) = T ^ (2 * H + 1) / (2 * H + 1) by
      rw [intervalIntegral.integral_congr (f := fun s : ℝ ↦ |s| ^ (2 * H))
        (g := fun s : ℝ ↦ s ^ (2 * H)) fun s hs ↦ by
          dsimp only; rw [abs_of_nonneg ((Set.uIcc_of_le (ht0.trans htT) ▸ hs).1)],
        integral_rpow_zero_to h2H1_gt T],
    show ∫ s in (0 : ℝ)..t, |t - s| ^ (2 * H) = t ^ (2 * H + 1) / (2 * H + 1) by
      rw [intervalIntegral.integral_congr (f := fun s : ℝ ↦ |t - s| ^ (2 * H))
        (g := fun s : ℝ ↦ (t - s) ^ (2 * H)) fun s hs ↦ by
          dsimp only; rw [abs_of_nonneg (sub_nonneg.mpr (Set.uIcc_of_le ht0 ▸ hs).2)],
        intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (2 * H)) t, sub_self, sub_zero,
        integral_rpow_zero_to h2H1_gt t],
    show ∫ s in t..T, |t - s| ^ (2 * H) = (T - t) ^ (2 * H + 1) / (2 * H + 1) by
      rw [intervalIntegral.integral_congr (f := fun s : ℝ ↦ |t - s| ^ (2 * H))
        (g := fun s : ℝ ↦ (s - t) ^ (2 * H)) fun s hs ↦ by
          dsimp only; rw [abs_of_nonpos (sub_nonpos.mpr (Set.uIcc_of_le htT ▸ hs).1), neg_sub],
        intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ (2 * H)) t, sub_self,
        integral_rpow_zero_to h2H1_gt (T - t)],
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, abs_of_nonneg ht0]; ring

/-- Exact inner product between `scaledFbmAreaKer D H 0 T` and `scaledFbmKer D H T`
(`0 < H`, `0 ≤ T`). -/
theorem inner_scaledFbmAreaKer_scaledFbmKer {D H : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] (hH : 0 < H) {T : ℝ} (hT : 0 ≤ T) :
    ⟪scaledFbmAreaKer D H 0 T, scaledFbmKer D H T⟫ = D * T ^ (2 * H + 1) := by
  rw [inner_scaledFbmAreaKer_scaledFbmKer_of_le hH hT le_rfl]
  simp only [sub_self, Real.zero_rpow (by positivity : 2 * H + 1 ≠ 0), zero_div, zero_add,
    rpow_one_add T (2 * H) hT (by positivity)]

/-- Exact squared norm of `scaledFbmAreaKer D H 0 T` (`0 < H`, `0 ≤ T`). -/
theorem inner_scaledFbmAreaKer_self {D H : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] (hH : 0 < H) {T : ℝ} (hT : 0 ≤ T) :
    ⟪scaledFbmAreaKer D H 0 T, scaledFbmAreaKer D H 0 T⟫ = D * T ^ (2 * H + 2) / (1 + H) := by
  rw [scaledFbmAreaKer]
  change (innerSL ℝ (scaledFbmAreaKer D H 0 T)) (∫ t in (0 : ℝ)..T, scaledFbmKer D H t) = _
  rw [← (innerSL ℝ (scaledFbmAreaKer D H 0 T)).intervalIntegral_comp_comm
    (continuous_scaledFbmKer hH).continuousOn.intervalIntegrable]
  have hcongr : ∫ t in (0 : ℝ)..T,
        (innerSL ℝ (scaledFbmAreaKer D H 0 T)) (scaledFbmKer D H t) =
      ∫ t in (0 : ℝ)..T, D * ((T ^ (2 * H + 1) - t ^ (2 * H + 1) - (T - t) ^ (2 * H + 1)) /
        (2 * H + 1) + T * t ^ (2 * H)) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hT] at ht
      exact inner_scaledFbmAreaKer_scaledFbmKer_of_le hH ht.1 ht.2
  rw [hcongr, intervalIntegral.integral_const_mul]
  have h2H1_pos : 0 < 2 * H + 1 := by positivity
  have h2H2_gt : -1 < 2 * H + 1 := by linarith
  have hpow : T * T ^ (2 * H + 1) = T ^ (2 * H + 2) :=
    (rpow_one_add T (2 * H + 1) hT h2H1_pos).trans (by ring_nf)
  have hi_t : IntervalIntegrable (fun t : ℝ ↦ t ^ (2 * H + 1)) volume 0 T :=
    (by fun_prop (disch := exact h2H1_pos.le) :
      Continuous fun t : ℝ ↦ t ^ (2 * H + 1)).continuousOn.intervalIntegrable
  have hi_Tt : IntervalIntegrable (fun t : ℝ ↦ (T - t) ^ (2 * H + 1)) volume 0 T :=
    (by fun_prop (disch := exact h2H1_pos.le) :
      Continuous fun t : ℝ ↦ (T - t) ^ (2 * H + 1)).continuousOn.intervalIntegrable
  have hi_2H : IntervalIntegrable (fun t : ℝ ↦ t ^ (2 * H)) volume 0 T :=
    (by fun_prop (disch := positivity) :
      Continuous fun t : ℝ ↦ t ^ (2 * H)).continuousOn.intervalIntegrable
  rw [intervalIntegral.integral_add (((intervalIntegrable_const.sub hi_t).sub hi_Tt).div_const _)
      (hi_2H.const_mul T),
    intervalIntegral.integral_div, intervalIntegral.integral_sub (intervalIntegrable_const.sub hi_t)
      hi_Tt, intervalIntegral.integral_sub intervalIntegrable_const hi_t,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    hpow, integral_rpow_zero_to h2H2_gt T,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (2 * H + 1)) T, sub_self, sub_zero,
    integral_rpow_zero_to h2H2_gt T, integral_rpow_zero_to (by linarith : -1 < 2 * H) T,
    show (2 * H + 1 : ℝ) + 1 = 2 * H + 2 by ring, ← mul_div_assoc, hpow]
  field_simp [h2H1_pos.ne', (by positivity : 2 * H + 2 ≠ 0), (by positivity : 1 + H ≠ 0)]; ring

end ScaledFbmAreaKernels

/-! ### Unitary time-reversal, time-shift, and one-sided Cameron–Martin embedding -/

section ScaledFbmRKHSSymmetries

private lemma dense_span_rkhsKer {α : Type*} (K : Matrix α α (ℝ →L[ℝ] ℝ)) [Fact K.PosSemidef] :
    Dense (Submodule.span ℝ (Set.range fun s : α ↦ RKHS.kerFun (RKHS.OfKernel K) s 1) :
      Set (RKHS.OfKernel K)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  refine top_unique ((RKHS.kerFun_dense (RKHS.OfKernel K)) ▸
    Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_))
  rintro _ ⟨s, v, rfl⟩
  rw [show RKHS.kerFun (RKHS.OfKernel K) s v = v • RKHS.kerFun (RKHS.OfKernel K) s 1 by
    simpa using map_smul (RKHS.kerFun (RKHS.OfKernel K) s) v 1]
  exact Submodule.smul_mem _ v (Submodule.subset_span ⟨s, rfl⟩)

private noncomputable def scaledFbmAffineIso (D H : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : H ≠ 0) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (c : ℝ) :
    ScaledFbmRKHS D H ≃ₗᵢ[ℝ] ScaledFbmRKHS D H :=
  let hK := matrixPosSemidef_of_opKernel (Fact.out : (scaledTwoSidedFbmOpKernel D H).PosSemidef)
  let χ : ℝ → ScaledFbmRKHS D H := fun s ↦ scaledFbmKer D H (σ * s + c) - scaledFbmKer D H c
  have hχ : ∀ s t : ℝ, ⟪χ s, χ t⟫ = scaledTwoSidedFbmCov D H s t := fun s t ↦ by
    simp only [χ, inner_sub_left, inner_sub_right, inner_scaledFbmKer_scaledFbmKer]
    have hshift := scaledTwoSidedFbmCov_shift_increment D hH (σ * s) (σ * t) c
    have hscale := scaledTwoSidedFbmCov_scale D H σ s t
    rw [(by rcases hσ with rfl | rfl <;> norm_num : |σ| = 1), Real.one_rpow, one_mul] at hscale
    linarith
  have hχdense : (Submodule.span ℝ (Set.range χ)).topologicalClosure = ⊤ := by
    refine top_unique ((Submodule.dense_iff_topologicalClosure_eq_top.1
      (dense_span_rkhsKer (scaledTwoSidedFbmOpKernel D H))) ▸
      Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_))
    rintro _ ⟨u, rfl⟩
    change scaledFbmKer D H u ∈ Submodule.span ℝ (Set.range χ)
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [show scaledFbmKer D H u = χ (σ * (u - c)) + (-χ (-σ * c)) by
      dsimp only [χ]
      rw [show σ * (σ * (u - c)) + c = (σ * σ) * (u - c) + c by ring,
        show σ * (-σ * c) + c = -(σ * σ) * c + c by ring, hσ2,
        show (1 : ℝ) * (u - c) + c = u by ring, show -(1 : ℝ) * c + c = 0 by ring,
        scaledFbmKer_zero D hH, zero_sub, neg_neg, sub_add_cancel]]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨σ * (u - c), rfl⟩)
      (Submodule.neg_mem _ (Submodule.subset_span ⟨-σ * c, rfl⟩))
  (Matrix.PosSemidef.kolmogorovEquiv hK (scaledFbmKer D H)
    (inner_scaledFbmKer_scaledFbmKer D H)
    (Submodule.dense_iff_topologicalClosure_eq_top.1 (dense_span_rkhsKer _))).symm.trans
    (Matrix.PosSemidef.kolmogorovEquiv hK χ hχ hχdense)

private lemma scaledFbmAffineIso_ker (D H : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : H ≠ 0) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (c s : ℝ) :
    scaledFbmAffineIso D H hH σ hσ c (scaledFbmKer D H s) =
      scaledFbmKer D H (σ * s + c) - scaledFbmKer D H c := by
  let hK := matrixPosSemidef_of_opKernel (Fact.out : (scaledTwoSidedFbmOpKernel D H).PosSemidef)
  dsimp only [scaledFbmAffineIso, LinearIsometryEquiv.trans_apply]
  have h1 : (Matrix.PosSemidef.kolmogorovEquiv hK (scaledFbmKer D H)
      (inner_scaledFbmKer_scaledFbmKer D H)
      (Submodule.dense_iff_topologicalClosure_eq_top.1 (dense_span_rkhsKer _))).symm
      (scaledFbmKer D H s) = Matrix.PosSemidef.kolmogorovFeature hK s := by
    rw [LinearIsometryEquiv.symm_apply_eq, Matrix.PosSemidef.kolmogorovEquiv_apply]
  exact (congrArg _ h1).trans (Matrix.PosSemidef.kolmogorovEquiv_apply hK _ _ _ s)

private lemma scaledFbmAffineIso_symm (D H : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : H ≠ 0) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (c : ℝ) :
    (scaledFbmAffineIso D H hH σ hσ c).symm = scaledFbmAffineIso D H hH σ hσ (-σ * c) := by
  ext1 x; rw [LinearIsometryEquiv.symm_apply_eq]
  refine closure_minimal (fun y (hy : y ∈ Submodule.span ℝ (Set.range (scaledFbmKer D H))) ↦ ?_)
    (isClosed_eq continuous_id ((scaledFbmAffineIso D H hH σ hσ c).continuous.comp
      (scaledFbmAffineIso D H hH σ hσ (-σ * c)).continuous))
    ((dense_span_rkhsKer (scaledTwoSidedFbmOpKernel D H)).closure_eq ▸ Set.mem_univ x)
  change y = scaledFbmAffineIso D H hH σ hσ c (scaledFbmAffineIso D H hH σ hσ (-σ * c) y)
  induction hy using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨s, rfl⟩
    rw [scaledFbmAffineIso_ker, map_sub, scaledFbmAffineIso_ker, scaledFbmAffineIso_ker]
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [show σ * (σ * s + -σ * c) + c = (σ * σ) * (s - c) + c by ring,
      show σ * (-σ * c) + c = -(σ * σ) * c + c by ring, hσ2,
      show (1 : ℝ) * (s - c) + c = s by ring, show -(1 : ℝ) * c + c = 0 by ring,
      scaledFbmKer_zero D hH, zero_sub]; abel
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, map_add, ← hu, ← hv]
  | smul r u _ hu => rw [map_smul, map_smul, ← hu]

private lemma scaledFbmAffineIso_apply (D H : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : H ≠ 0) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (c : ℝ) (f : ScaledFbmRKHS D H) (t : ℝ) :
    (scaledFbmAffineIso D H hH σ hσ c f) t = f (σ * t - σ * c) - f (-σ * c) := by
  rw [← scaledFbmKer_inner D H t,
    show ⟪scaledFbmKer D H t, scaledFbmAffineIso D H hH σ hσ c f⟫ =
        ⟪(scaledFbmAffineIso D H hH σ hσ c).symm (scaledFbmKer D H t), f⟫ from by
      conv_lhs => rw [← (scaledFbmAffineIso D H hH σ hσ c).apply_symm_apply (scaledFbmKer D H t)]
      exact (scaledFbmAffineIso D H hH σ hσ c).inner_map_map _ _,
    scaledFbmAffineIso_symm, scaledFbmAffineIso_ker, inner_sub_left, scaledFbmKer_inner,
    scaledFbmKer_inner]; ring_nf

/-- **Unitary time-reversal on `ScaledFbmRKHS D H`**: maps `f` to `t ↦ f (t₀ - t) - f t₀`. -/
noncomputable def scaledFbmRevIso (D H : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : H ≠ 0) (t₀ : ℝ) : ScaledFbmRKHS D H ≃ₗᵢ[ℝ] ScaledFbmRKHS D H :=
  scaledFbmAffineIso D H hH (-1) (Or.inr rfl) t₀

/-- Action of `scaledFbmRevIso` on reproducing kernel elements `scaledFbmKer D H s`. -/
theorem scaledFbmRevIso_scaledFbmKer (D H : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : H ≠ 0) (t₀ s : ℝ) :
    scaledFbmRevIso D H hH t₀ (scaledFbmKer D H s) =
      scaledFbmKer D H (t₀ - s) - scaledFbmKer D H t₀ := by
  rw [scaledFbmRevIso, scaledFbmAffineIso_ker, show (-1 : ℝ) * s + t₀ = t₀ - s by ring]

/-- `scaledFbmRevIso` is an involution:
`(scaledFbmRevIso D H hH t₀).symm = scaledFbmRevIso D H hH t₀`. -/
@[simp]
theorem scaledFbmRevIso_symm (D H : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : H ≠ 0) (t₀ : ℝ) :
    (scaledFbmRevIso D H hH t₀).symm = scaledFbmRevIso D H hH t₀ := by
  rw [scaledFbmRevIso, scaledFbmAffineIso_symm, show -(-1 : ℝ) * t₀ = t₀ by ring]

/-- Pointwise formula for unitary time-reversal:
`(scaledFbmRevIso D H hH t₀ f) t = f (t₀ - t) - f t₀`. -/
@[simp]
theorem scaledFbmRevIso_apply (D H : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : H ≠ 0) (t₀ : ℝ) (f : ScaledFbmRKHS D H) (t : ℝ) :
    (scaledFbmRevIso D H hH t₀ f) t = f (t₀ - t) - f t₀ := by
  rw [scaledFbmRevIso, scaledFbmAffineIso_apply,
    show (-1 : ℝ) * t - (-1 : ℝ) * t₀ = t₀ - t by ring, show -(-1 : ℝ) * t₀ = t₀ by ring]

/-- **Unitary time-shift on `ScaledFbmRKHS D H`**: maps `f` to `t ↦ f (t + t₀) - f t₀`. -/
noncomputable def scaledFbmShiftIso (D H : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : H ≠ 0) (t₀ : ℝ) : ScaledFbmRKHS D H ≃ₗᵢ[ℝ] ScaledFbmRKHS D H :=
  scaledFbmAffineIso D H hH 1 (Or.inl rfl) (-t₀)

/-- Action of `scaledFbmShiftIso` on reproducing kernel elements `scaledFbmKer D H s`. -/
theorem scaledFbmShiftIso_scaledFbmKer (D H : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : H ≠ 0) (t₀ s : ℝ) :
    scaledFbmShiftIso D H hH t₀ (scaledFbmKer D H s) =
      scaledFbmKer D H (s - t₀) - scaledFbmKer D H (-t₀) := by
  rw [scaledFbmShiftIso, scaledFbmAffineIso_ker, show (1 : ℝ) * s + -t₀ = s - t₀ by ring]

/-- Inverse of `scaledFbmShiftIso`:
`(scaledFbmShiftIso D H hH t₀).symm = scaledFbmShiftIso D H hH (-t₀)`. -/
@[simp]
theorem scaledFbmShiftIso_symm (D H : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : H ≠ 0) (t₀ : ℝ) :
    (scaledFbmShiftIso D H hH t₀).symm = scaledFbmShiftIso D H hH (-t₀) := by
  rw [scaledFbmShiftIso, scaledFbmAffineIso_symm, show -(1 : ℝ) * -t₀ = -(-t₀) by ring]; rfl

/-- Pointwise formula for unitary time-shift:
`(scaledFbmShiftIso D H hH t₀ f) t = f (t + t₀) - f t₀`. -/
@[simp]
theorem scaledFbmShiftIso_apply (D H : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : H ≠ 0) (t₀ : ℝ) (f : ScaledFbmRKHS D H) (t : ℝ) :
    (scaledFbmShiftIso D H hH t₀ f) t = f (t + t₀) - f t₀ := by
  rw [scaledFbmShiftIso, scaledFbmAffineIso_apply,
    show (1 : ℝ) * t - (1 : ℝ) * -t₀ = t + t₀ by ring, show -(1 : ℝ) * -t₀ = t₀ by ring]

/-- At `t₀ = 0`, `scaledFbmShiftIso` is the identity isometry. -/
@[simp]
theorem scaledFbmShiftIso_zero (D H : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : H ≠ 0) :
    scaledFbmShiftIso D H hH 0 = LinearIsometryEquiv.refl ℝ (ScaledFbmRKHS D H) := by
  ext f t; simp [hH]

private noncomputable def scaledOneSidedKolmogorovEquiv (D H : ℝ)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    (hK₁ : Matrix.PosSemidef (scaledOneSidedFbmCov D H)) :
    Matrix.PosSemidef.KolmogorovSpace hK₁ ≃ₗᵢ[ℝ] ScaledOneSidedFbmRKHS D H :=
  Matrix.PosSemidef.kolmogorovEquiv hK₁ (scaledOneSidedFbmKer D H)
    (fun s t ↦ by simp [scaledOneSidedFbmCov_symm])
    (Submodule.dense_iff_topologicalClosure_eq_top.1 (dense_span_rkhsKer _))

/-- **Isometric embedding of `ScaledOneSidedFbmRKHS D H` into `ScaledFbmRKHS D H`**. -/
noncomputable def scaledOneSidedToTwoSidedRKHS (D H : ℝ)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    ScaledOneSidedFbmRKHS D H →ₗᵢ[ℝ] ScaledFbmRKHS D H :=
  let hK₁ := matrixPosSemidef_of_opKernel (Fact.out : (scaledOneSidedFbmOpKernel D H).PosSemidef)
  (Matrix.PosSemidef.kolmogorovIsometry hK₁ (fun t : ℝ≥0 ↦ scaledFbmKer D H (t : ℝ))
    (fun s t ↦ by simp [scaledTwoSidedFbmCov_coe_coe, scaledOneSidedFbmCov_symm])).comp
    (scaledOneSidedKolmogorovEquiv D H hK₁).symm.toLinearIsometry

/-- Action of `scaledOneSidedToTwoSidedRKHS` on reproducing kernel elements. -/
@[simp]
theorem scaledOneSidedToTwoSidedRKHS_ker (D H : ℝ)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] (t : ℝ≥0) :
    scaledOneSidedToTwoSidedRKHS D H (scaledOneSidedFbmKer D H t) = scaledFbmKer D H (t : ℝ) := by
  let hK₁ := matrixPosSemidef_of_opKernel (Fact.out : (scaledOneSidedFbmOpKernel D H).PosSemidef)
  dsimp only [scaledOneSidedToTwoSidedRKHS, LinearIsometry.comp_apply,
    LinearIsometryEquiv.coe_coe]
  have h1 : (scaledOneSidedKolmogorovEquiv D H hK₁).symm (scaledOneSidedFbmKer D H t) =
      Matrix.PosSemidef.kolmogorovFeature hK₁ t := by
    rw [LinearIsometryEquiv.symm_apply_eq, scaledOneSidedKolmogorovEquiv,
      Matrix.PosSemidef.kolmogorovEquiv_apply]
  exact (congrArg _ h1).trans (Matrix.PosSemidef.kolmogorovIsometry_apply hK₁ _ _ t)

/-- On `t : ℝ≥0`, `scaledOneSidedToTwoSidedRKHS D H g` agrees pointwise with `g`. -/
@[simp]
theorem scaledOneSidedToTwoSidedRKHS_apply_coe (D H : ℝ)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (g : ScaledOneSidedFbmRKHS D H) (t : ℝ≥0) :
    (scaledOneSidedToTwoSidedRKHS D H g) (t : ℝ) = g t := by
  rw [← scaledFbmKer_inner D H (t : ℝ), ← scaledOneSidedToTwoSidedRKHS_ker D H t,
    (scaledOneSidedToTwoSidedRKHS D H).inner_map_map, scaledOneSidedFbmKer_inner]

/-- `scaledOneSidedToTwoSidedRKHS` maps `scaledOneSidedFbmAreaKer D H a b` to
`scaledFbmAreaKer D H a b`. -/
theorem scaledOneSidedToTwoSidedRKHS_areaKer (D H : ℝ)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] (a b : ℝ≥0) :
    scaledOneSidedToTwoSidedRKHS D H (scaledOneSidedFbmAreaKer D H a b) =
      scaledFbmAreaKer D H a b := by
  rw [scaledOneSidedFbmAreaKer, scaledFbmAreaKer,
    ← (scaledOneSidedToTwoSidedRKHS D H).intervalIntegral_comp_comm
      (μ := volume) (fun t : ℝ ↦ scaledOneSidedFbmKer D H t.toNNReal)
      (a := (a : ℝ)) (b := (b : ℝ))]
  exact intervalIntegral.integral_congr fun t ht ↦ by
    rw [scaledOneSidedToTwoSidedRKHS_ker, Real.coe_toNNReal t (by
      rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [a.coe_nonneg, b.coe_nonneg])]

/-- Exact inner product between `scaledOneSidedFbmAreaKer D H 0 T` and
`scaledOneSidedFbmKer D H T` (`0 < H`). -/
theorem inner_scaledOneSidedFbmAreaKer_scaledOneSidedFbmKer {D H : ℝ}
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] (hH : 0 < H) (T : ℝ≥0) :
    ⟪scaledOneSidedFbmAreaKer D H 0 T, scaledOneSidedFbmKer D H T⟫ =
      D * (T : ℝ) ^ (2 * H + 1) := by
  rw [← (scaledOneSidedToTwoSidedRKHS D H).inner_map_map,
    scaledOneSidedToTwoSidedRKHS_areaKer, scaledOneSidedToTwoSidedRKHS_ker,
    NNReal.coe_zero, inner_scaledFbmAreaKer_scaledFbmKer hH T.coe_nonneg]

/-- Exact squared norm of `scaledOneSidedFbmAreaKer D H 0 T` (`0 < H`). -/
theorem inner_scaledOneSidedFbmAreaKer_self {D H : ℝ}
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] (hH : 0 < H) (T : ℝ≥0) :
    ⟪scaledOneSidedFbmAreaKer D H 0 T, scaledOneSidedFbmAreaKer D H 0 T⟫ =
      D * (T : ℝ) ^ (2 * H + 2) / (1 + H) := by
  rw [← (scaledOneSidedToTwoSidedRKHS D H).inner_map_map,
    scaledOneSidedToTwoSidedRKHS_areaKer, NNReal.coe_zero,
    inner_scaledFbmAreaKer_self hH T.coe_nonneg]

/-- **Orthogonal restriction from `ScaledFbmRKHS D H` to `ScaledOneSidedFbmRKHS D H`**. -/
noncomputable def scaledTwoSidedToOneSidedRKHS (D H : ℝ)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    ScaledFbmRKHS D H →L[ℝ] ScaledOneSidedFbmRKHS D H :=
  (scaledOneSidedToTwoSidedRKHS D H).toContinuousLinearMap.adjoint

/-- Pointwise restriction formula: `(scaledTwoSidedToOneSidedRKHS D H f) t = f (t : ℝ)`. -/
@[simp]
theorem scaledTwoSidedToOneSidedRKHS_apply (D H : ℝ)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (f : ScaledFbmRKHS D H) (t : ℝ≥0) : (scaledTwoSidedToOneSidedRKHS D H f) t = f (t : ℝ) := by
  rw [← scaledOneSidedFbmKer_inner D H t, scaledTwoSidedToOneSidedRKHS,
    ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
    scaledOneSidedToTwoSidedRKHS_ker, scaledFbmKer_inner]

/-- Action of `scaledTwoSidedToOneSidedRKHS` on reproducing kernel elements
`scaledFbmKer D H (t : ℝ)`. -/
@[simp]
theorem scaledTwoSidedToOneSidedRKHS_ker_coe (D H : ℝ)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] (t : ℝ≥0) :
    scaledTwoSidedToOneSidedRKHS D H (scaledFbmKer D H (t : ℝ)) =
      scaledOneSidedFbmKer D H t := by
  ext s; simp [scaledTwoSidedFbmCov_coe_coe]

/-- `scaledTwoSidedToOneSidedRKHS` is a left inverse to `scaledOneSidedToTwoSidedRKHS`. -/
@[simp]
theorem scaledTwoSidedToOneSidedRKHS_comp_embedding (D H : ℝ)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] (g : ScaledOneSidedFbmRKHS D H) :
    scaledTwoSidedToOneSidedRKHS D H (scaledOneSidedToTwoSidedRKHS D H g) = g := by ext s; simp

/-- `scaledTwoSidedToOneSidedRKHS` is a contraction
(`‖scaledTwoSidedToOneSidedRKHS D H f‖ ≤ ‖f‖`). -/
theorem norm_scaledTwoSidedToOneSidedRKHS_le (D H : ℝ)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] (f : ScaledFbmRKHS D H) :
    ‖scaledTwoSidedToOneSidedRKHS D H f‖ ≤ ‖f‖ := by
  set g := scaledTwoSidedToOneSidedRKHS D H f
  have hcs : ‖g‖ ^ 2 ≤ ‖g‖ * ‖f‖ := by
    rw [← real_inner_self_eq_norm_sq,
      show ⟪g, g⟫ = ⟪scaledOneSidedToTwoSidedRKHS D H g, f⟫ from by
        dsimp only [g]
        rw [scaledTwoSidedToOneSidedRKHS, ContinuousLinearMap.adjoint_inner_right]; rfl]
    exact (real_inner_le_norm _ _).trans_eq (by simp)
  nlinarith [norm_nonneg g, norm_nonneg f]

end ScaledFbmRKHSSymmetries

end ProbabilityTheory
