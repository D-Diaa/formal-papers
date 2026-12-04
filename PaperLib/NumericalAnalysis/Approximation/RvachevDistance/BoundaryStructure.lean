module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.Gradient

/-!
# Rvachev Boundary Normalizer, Transfinite Interpolation, and Solution Structures

Formalization of Rvachev boundary normalizers, generalized Taylor solution structures,
Shepard–Rvachev transfinite boundary interpolation, and exact boundary-condition solution
structures (Dirichlet, Neumann, Robin, clamped, and mixed Dirichlet–Robin Approaches I and II)
on real Hilbert and normed spaces using Mathlib's Riesz gradient `∇`.

## Main definitions

- Boundary normalizer & generalized Taylor structure:
  `PaperLib.Rvachev.rvachevShift`, `PaperLib.Rvachev.rvachevNormalizer`,
  `PaperLib.Rvachev.outwardDerivOp`, `PaperLib.Rvachev.rvachevLinearizedNormalizer`,
  `PaperLib.Rvachev.generalizedTaylorStructure`.
- Dirichlet, Neumann, Robin & clamped structures:
  `PaperLib.Rvachev.dirichletStructure`, `PaperLib.Rvachev.neumannStructure`,
  `PaperLib.Rvachev.robinStructure`, `PaperLib.Rvachev.clampedStructure`.
- Shepard–Rvachev transfinite interpolation:
  `PaperLib.Rvachev.shepardProductNum`, `PaperLib.Rvachev.shepardProductWeight`,
  `PaperLib.Rvachev.shepardInvWeight`, `PaperLib.Rvachev.shepardInterpolant`.
- Mixed Dirichlet–Robin structures:
  `PaperLib.Rvachev.mixedBCApproachI`, `PaperLib.Rvachev.mixedBCApproachII`.

## Main results

- Boundary normalizer & generalized Taylor structure:
  `PaperLib.Rvachev.hasFDerivAt_rvachevShift`, `PaperLib.Rvachev.hasFDerivAt_rvachevNormalizer`,
  `PaperLib.Rvachev.hasGradientAt_rvachevNormalizer`,
  `PaperLib.Rvachev.inner_gradient_rvachevNormalizer_inward`,
  `PaperLib.Rvachev.inner_gradient_rvachevNormalizer_outward`,
  `PaperLib.Rvachev.hasFDerivAt_generalizedTaylorStructure`,
  `PaperLib.Rvachev.inner_gradient_generalizedTaylorStructure`.
- Dirichlet, Neumann, Robin & clamped structures:
  `PaperLib.Rvachev.hasFDerivAt_robinStructure`, `PaperLib.Rvachev.hasGradientAt_robinStructure`,
  `PaperLib.Rvachev.robinStructure_bc`, `PaperLib.Rvachev.neumannStructure_bc`,
  `PaperLib.Rvachev.hasFDerivAt_clampedStructure_zero`,
  `PaperLib.Rvachev.gradient_clampedStructure_eq_zero`.
- Shepard–Rvachev transfinite interpolation:
  `PaperLib.Rvachev.shepardProductWeight_eq_shepardInvWeight`,
  `PaperLib.Rvachev.sum_shepardProductWeight`, `PaperLib.Rvachev.shepardProductWeight_eq_one`,
  `PaperLib.Rvachev.shepardProductWeight_eq_zero`, `PaperLib.Rvachev.shepardInterpolant_eq`,
  `PaperLib.Rvachev.hasFDerivAt_shepardInterpolant`, `PaperLib.Rvachev.fderiv_shepardInterpolant`.
- Mixed Dirichlet–Robin structures:
  `PaperLib.Rvachev.mixedBCApproachI_dirichlet`, `PaperLib.Rvachev.mixedBCApproachI_robin`,
  `PaperLib.Rvachev.mixedBCApproachII_dirichlet`, `PaperLib.Rvachev.mixedBCApproachII_eq_u₂`,
  `PaperLib.Rvachev.hasFDerivAt_mixedBCApproachII_robin`,
  `PaperLib.Rvachev.mixedBCApproachII_robin`.

## References

- Vadim Shapiro, *Semi-analytic geometry with R-functions*, Acta Numerica 16 (2007), 239–303,
  `doi:10.1017/s096249290631001x`.
- William J. Gordon and James A. Wixom, *Shepard's method of metric interpolation to bivariate
  and multivariate interpolation*, Math. Comp. 32 (1978), 253–264,
  `doi:10.1090/s0025-5718-1978-0458027-6`.
- Rolf Farwig, *Rate of convergence of Shepard's global interpolation formula*, Math. Comp. 46
  (1986), 577–590, `doi:10.1090/s0025-5718-1986-0829627-0`.
-/

public section

open Filter Topology
open scoped Gradient InnerProductSpace

namespace PaperLib.Rvachev

/-! ### Private Calculus Helpers -/

section CalculusHelpers

private lemma hasFDerivAt_smul_of_eq_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : E → ℝ} {v : E → F} {dφ : E →L[ℝ] ℝ} {x : E}
    (hφ : HasFDerivAt φ dφ x) (hz : φ x = 0) (hv : ContinuousAt v x) :
    HasFDerivAt (fun y ↦ φ y • v y) (dφ.smulRight (v x)) x := by
  rw [hasFDerivAt_iff_isLittleO]
  have h1 : (fun y ↦ (φ y - φ x - dφ (y - x)) • v x) =o[𝓝 x] (fun y ↦ y - x) := by
    have hφo := (hasFDerivAt_iff_isLittleO.mp hφ).norm_left.norm_right
    have hconst : (fun (_ : E) ↦ ‖v x‖) =O[𝓝 x] (fun _ ↦ (1 : ℝ)) :=
      Asymptotics.isBigO_const_one ℝ ‖v x‖ (𝓝 x)
    have hmul := hφo.mul_isBigO hconst
    rw [Asymptotics.isLittleO_iff] at hmul ⊢
    intro c hc
    filter_upwards [hmul hc] with y hy
    simpa [norm_smul, mul_one] using hy
  have h2 : (fun y ↦ (φ y - φ x) • (v y - v x)) =o[𝓝 x] (fun y ↦ y - x) := by
    have hφO := hφ.isBigO_sub.norm_left.norm_right
    have hvo : (fun y ↦ ‖v y - v x‖) =o[𝓝 x] (fun _ ↦ (1 : ℝ)) := by
      rw [Asymptotics.isLittleO_one_iff]
      simpa only [norm_zero] using (tendsto_sub_nhds_zero_iff.mpr hv).norm
    have hmul := hφO.mul_isLittleO hvo
    rw [Asymptotics.isLittleO_iff] at hmul ⊢
    intro c hc
    filter_upwards [hmul hc] with y hy
    simpa [norm_smul, mul_one] using hy
  refine (h1.add h2).congr_left fun y ↦ ?_
  simp only [hz, sub_zero, zero_smul, ContinuousLinearMap.smulRight_apply, smul_sub, sub_smul]
  abel

private lemma hasFDerivAt_mul_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ v : E → ℝ} {dφ : E →L[ℝ] ℝ} {x : E}
    (hφ : HasFDerivAt φ dφ x) (hz : φ x = 0) (hv : ContinuousAt v x) :
    HasFDerivAt (fun y ↦ φ y * v y) (v x • dφ) x := by
  have h := hasFDerivAt_smul_of_eq_zero hφ hz hv
  refine h.congr_fderiv ?_
  ext w
  simp [mul_comm]

private lemma hasFDerivAt_pow_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {x : E} {k : ℕ}
    (hφ : DifferentiableAt ℝ φ x) (hz : φ x = 0) (hk : 2 ≤ k) :
    HasFDerivAt (fun y ↦ (φ y) ^ k) (0 : E →L[ℝ] ℝ) x := by
  have hcomp := HasDerivAt.comp_hasFDerivAt x (hasDerivAt_pow k (φ x)) hφ.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  have hk1 : k - 1 ≠ 0 := by omega
  rw [hz, zero_pow hk1, mul_zero, zero_smul]

private lemma hasFDerivAt_pow_mul_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ v : E → ℝ} {x : E} {k : ℕ}
    (hφ : DifferentiableAt ℝ φ x) (hz : φ x = 0) (hk : 2 ≤ k) (hv : ContinuousAt v x) :
    HasFDerivAt (fun y ↦ (φ y) ^ k * v y) (0 : E →L[ℝ] ℝ) x := by
  have hpow := hasFDerivAt_pow_of_eq_zero hφ hz hk
  have hzpow : (φ x) ^ k = 0 := by rw [hz, zero_pow (by omega)]
  simpa using hasFDerivAt_mul_of_eq_zero hpow hzpow hv

private lemma hasGradientAt_of_hasFDerivAt_add_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f u φ : E → ℝ} {a : ℝ} {x : E}
    (hf : HasFDerivAt f (fderiv ℝ u x + a • fderiv ℝ φ x) x) :
    HasGradientAt f (∇ u x + a • ∇ φ x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  rw [map_add, map_smul, toDual_gradient, toDual_gradient]

end CalculusHelpers

/-! ### Rvachev Boundary Normalizer -/

section RvachevNormalizer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Rvachev boundary projection shift `P_φ(x) = x - φ(x) • ∇ φ(x)`. -/
noncomputable def rvachevShift (φ : E → ℝ) (x : E) : E :=
  x - φ x • ∇ φ x

theorem rvachevShift_def (φ : E → ℝ) (x : E) :
    rvachevShift φ x = x - φ x • ∇ φ x := by rfl

/-- On the zero level set `φ x = 0`, the Rvachev shift fixes `x`. -/
@[simp]
theorem rvachevShift_eq_self {φ : E → ℝ} {x : E} (hφ : φ x = 0) :
    rvachevShift φ x = x := by
  rw [rvachevShift_def, hφ, zero_smul, sub_zero]

/-- At a boundary point `φ x = 0` where `φ` is differentiable and `∇ φ` is continuous, the
Fréchet derivative of `rvachevShift φ` is `v ↦ v - ⟪∇ φ x, v⟫_ℝ • ∇ φ x`. -/
theorem hasFDerivAt_rvachevShift {φ : E → ℝ} {x : E}
    (hφ : φ x = 0) (hdφ : DifferentiableAt ℝ φ x) (hcgrad : ContinuousAt (∇ φ) x) :
    HasFDerivAt (rvachevShift φ)
      (ContinuousLinearMap.id ℝ E - (innerSL ℝ (∇ φ x)).smulRight (∇ φ x)) x := by
  have hsmul := hasFDerivAt_smul_of_eq_zero hdφ.hasFDerivAt hφ hcgrad
  have hsub := (hasFDerivAt_id x).fun_sub hsmul
  refine (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext v
  simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  rw [← toDual_gradient]
  simp

/-- Pointwise evaluation of the Fréchet derivative of `rvachevShift φ` at a boundary point
`φ x = 0`. -/
theorem fderiv_rvachevShift_apply {φ : E → ℝ} {x : E}
    (hφ : φ x = 0) (hdφ : DifferentiableAt ℝ φ x) (hcgrad : ContinuousAt (∇ φ) x) (v : E) :
    fderiv ℝ (rvachevShift φ) x v = v - ⟪∇ φ x, v⟫_ℝ • ∇ φ x := by
  rw [(hasFDerivAt_rvachevShift hφ hdφ hcgrad).fderiv]
  simp

/-- The Rvachev boundary normalizer `u^*(x) = u(x - φ(x) • ∇ φ(x))`. -/
noncomputable def rvachevNormalizer (u φ : E → ℝ) (x : E) : ℝ :=
  u (rvachevShift φ x)

theorem rvachevNormalizer_def (u φ : E → ℝ) (x : E) :
    rvachevNormalizer u φ x = u (rvachevShift φ x) := by rfl

/-- On the zero level set `φ x = 0`, the Rvachev normalizer agrees with `u`. -/
@[simp]
theorem rvachevNormalizer_eq_of_zero {u φ : E → ℝ} {x : E} (hφ : φ x = 0) :
    rvachevNormalizer u φ x = u x := by
  rw [rvachevNormalizer_def, rvachevShift_eq_self hφ]

/-- Fréchet derivative of `rvachevNormalizer u φ` at a boundary point `φ x = 0`. -/
theorem hasFDerivAt_rvachevNormalizer {u φ : E → ℝ} {x : E}
    (hφ : φ x = 0) (hdφ : DifferentiableAt ℝ φ x) (hcgrad : ContinuousAt (∇ φ) x)
    (hdu : DifferentiableAt ℝ u x) :
    HasFDerivAt (rvachevNormalizer u φ)
      (innerSL ℝ (∇ u x - ⟪∇ u x, ∇ φ x⟫_ℝ • ∇ φ x)) x := by
  have hshift := hasFDerivAt_rvachevShift hφ hdφ hcgrad
  have hdu' : HasFDerivAt u (fderiv ℝ u x) (rvachevShift φ x) := by
    rw [rvachevShift_eq_self hφ]
    exact hdu.hasFDerivAt
  have hcomp : HasFDerivAt (u ∘ rvachevShift φ)
      ((fderiv ℝ u x).comp
        (ContinuousLinearMap.id ℝ E - (innerSL ℝ (∇ φ x)).smulRight (∇ φ x))) x :=
    hdu'.comp x hshift
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [← toDual_gradient]
  simp only [InnerProductSpace.toDual_apply_apply, inner_sub_right, inner_smul_right,
    inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  ring

/-- Gradient of `rvachevNormalizer u φ` at a boundary point `φ x = 0`:
`∇ (u^*) x = ∇ u x - ⟪∇ u x, ∇ φ x⟫_ℝ • ∇ φ x`. -/
theorem hasGradientAt_rvachevNormalizer {u φ : E → ℝ} {x : E}
    (hφ : φ x = 0) (hdφ : DifferentiableAt ℝ φ x) (hcgrad : ContinuousAt (∇ φ) x)
    (hdu : DifferentiableAt ℝ u x) :
    HasGradientAt (rvachevNormalizer u φ) (∇ u x - ⟪∇ u x, ∇ φ x⟫_ℝ • ∇ φ x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_rvachevNormalizer hφ hdφ hcgrad hdu).congr_fderiv ?_
  ext v
  simp

/-- Value of `∇ (rvachevNormalizer u φ) x` at a boundary point `φ x = 0`. -/
theorem gradient_rvachevNormalizer {u φ : E → ℝ} {x : E}
    (hφ : φ x = 0) (hdφ : DifferentiableAt ℝ φ x) (hcgrad : ContinuousAt (∇ φ) x)
    (hdu : DifferentiableAt ℝ u x) :
    ∇ (rvachevNormalizer u φ) x = ∇ u x - ⟪∇ u x, ∇ φ x⟫_ℝ • ∇ φ x :=
  (hasGradientAt_rvachevNormalizer hφ hdφ hcgrad hdu).gradient

/-- Annihilation of the inward normal derivative of `rvachevNormalizer u φ` at a normalized
boundary point (`φ x = 0` and `‖∇ φ x‖ = 1`). -/
theorem inner_gradient_rvachevNormalizer_inward {u φ : E → ℝ} {x : E}
    (hφ : φ x = 0) (hnorm : ‖∇ φ x‖ = 1) (hdφ : DifferentiableAt ℝ φ x)
    (hcgrad : ContinuousAt (∇ φ) x) (hdu : DifferentiableAt ℝ u x) :
    ⟪∇ (rvachevNormalizer u φ) x, ∇ φ x⟫_ℝ = 0 := by
  rw [gradient_rvachevNormalizer hφ hdφ hcgrad hdu, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, hnorm]
  ring

/-- Annihilation of the outward normal derivative of `rvachevNormalizer u φ` at a normalized
boundary point (`φ x = 0` and `‖∇ φ x‖ = 1`). -/
theorem inner_gradient_rvachevNormalizer_outward {u φ : E → ℝ} {x : E}
    (hφ : φ x = 0) (hnorm : ‖∇ φ x‖ = 1) (hdφ : DifferentiableAt ℝ φ x)
    (hcgrad : ContinuousAt (∇ φ) x) (hdu : DifferentiableAt ℝ u x) :
    ⟪∇ (rvachevNormalizer u φ) x, -∇ φ x⟫_ℝ = 0 := by
  rw [inner_neg_right, inner_gradient_rvachevNormalizer_inward hφ hnorm hdφ hcgrad hdu, neg_zero]

/-- The outward normal differential operator `D₁^φ u(x) = -⟪∇ φ x, ∇ u x⟫_ℝ`. -/
noncomputable def outwardDerivOp (φ u : E → ℝ) (x : E) : ℝ :=
  -⟪∇ φ x, ∇ u x⟫_ℝ

theorem outwardDerivOp_def (φ u : E → ℝ) (x : E) :
    outwardDerivOp φ u x = -⟪∇ φ x, ∇ u x⟫_ℝ := by rfl

/-- The linearized Rvachev normalizer `u_lin^*(x) = u(x) + φ(x) * D₁^φ u(x)`. -/
noncomputable def rvachevLinearizedNormalizer (u φ : E → ℝ) (x : E) : ℝ :=
  u x + φ x * outwardDerivOp φ u x

theorem rvachevLinearizedNormalizer_def (u φ : E → ℝ) (x : E) :
    rvachevLinearizedNormalizer u φ x = u x + φ x * outwardDerivOp φ u x := by rfl

/-- On the zero level set `φ x = 0`, the linearized Rvachev normalizer agrees with `u`. -/
@[simp]
theorem rvachevLinearizedNormalizer_eq_of_zero {u φ : E → ℝ} {x : E} (hφ : φ x = 0) :
    rvachevLinearizedNormalizer u φ x = u x := by
  rw [rvachevLinearizedNormalizer_def, hφ, zero_mul, add_zero]

/-- Gradient of `rvachevLinearizedNormalizer u φ` at a boundary point `φ x = 0`. -/
theorem hasGradientAt_rvachevLinearizedNormalizer {u φ : E → ℝ} {x : E}
    (hφ : φ x = 0) (hdφ : DifferentiableAt ℝ φ x) (hdu : DifferentiableAt ℝ u x)
    (hcgradφ : ContinuousAt (∇ φ) x) (hcgradu : ContinuousAt (∇ u) x) :
    HasGradientAt (rvachevLinearizedNormalizer u φ) (∇ u x - ⟪∇ u x, ∇ φ x⟫_ℝ • ∇ φ x) x := by
  have hcont : ContinuousAt (outwardDerivOp φ u) x := (hcgradφ.inner hcgradu).neg
  have hmul := hasFDerivAt_mul_of_eq_zero hdφ.hasFDerivAt hφ hcont
  have hf : HasFDerivAt (rvachevLinearizedNormalizer u φ)
      (fderiv ℝ u x + outwardDerivOp φ u x • fderiv ℝ φ x) x :=
    (hdu.hasFDerivAt.fun_add hmul).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hgrad := hasGradientAt_of_hasFDerivAt_add_smul hf
  have hcoeff : ∇ u x + outwardDerivOp φ u x • ∇ φ x = ∇ u x - ⟪∇ u x, ∇ φ x⟫_ℝ • ∇ φ x := by
    rw [outwardDerivOp_def, real_inner_comm, neg_smul, sub_eq_add_neg]
  simpa only [hcoeff] using hgrad

/-- Annihilation of the inward normal derivative of `rvachevLinearizedNormalizer u φ` at a
normalized boundary point (`φ x = 0` and `‖∇ φ x‖ = 1`). -/
theorem inner_gradient_rvachevLinearizedNormalizer_inward {u φ : E → ℝ} {x : E}
    (hφ : φ x = 0) (hnorm : ‖∇ φ x‖ = 1) (hdφ : DifferentiableAt ℝ φ x)
    (hdu : DifferentiableAt ℝ u x) (hcgradφ : ContinuousAt (∇ φ) x)
    (hcgradu : ContinuousAt (∇ u) x) :
    ⟪∇ (rvachevLinearizedNormalizer u φ) x, ∇ φ x⟫_ℝ = 0 := by
  rw [(hasGradientAt_rvachevLinearizedNormalizer hφ hdφ hdu hcgradφ hcgradu).gradient,
    inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hnorm]
  ring

end RvachevNormalizer

/-! ### Generalized Taylor Structure -/

section GeneralizedTaylorStructure

/-- The `m`-th order generalized Taylor solution structure
`u₀^*(x) + ∑_{k=1}^m (u_k^*(x) / k!) φ(x)^k + φ(x)^{m+1} ψ(x)`. -/
noncomputable def generalizedTaylorStructure {E : Type*} (m : ℕ) (u₀Star : E → ℝ)
    (uStar : ℕ → E → ℝ) (φ ψ : E → ℝ) (x : E) : ℝ :=
  u₀Star x + (∑ k ∈ Finset.Icc 1 m, (uStar k x / (Nat.factorial k : ℝ)) * (φ x) ^ k) +
    (φ x) ^ (m + 1) * ψ x

theorem generalizedTaylorStructure_def {E : Type*} (m : ℕ) (u₀Star : E → ℝ) (uStar : ℕ → E → ℝ)
    (φ ψ : E → ℝ) (x : E) :
    generalizedTaylorStructure m u₀Star uStar φ ψ x =
      u₀Star x + (∑ k ∈ Finset.Icc 1 m, (uStar k x / (Nat.factorial k : ℝ)) * (φ x) ^ k) +
        (φ x) ^ (m + 1) * ψ x := by rfl

/-- On the zero level set `φ x = 0`, `generalizedTaylorStructure` evaluates to `u₀Star x`. -/
@[simp]
theorem generalizedTaylorStructure_eq_of_zero {E : Type*} {m : ℕ} {u₀Star : E → ℝ}
    {uStar : ℕ → E → ℝ} {φ ψ : E → ℝ} {x : E} (hφ : φ x = 0) :
    generalizedTaylorStructure m u₀Star uStar φ ψ x = u₀Star x := by
  rw [generalizedTaylorStructure_def, hφ, zero_pow (Nat.succ_ne_zero m), zero_mul, add_zero]
  have hsum : ∑ k ∈ Finset.Icc 1 m, (uStar k x / (Nat.factorial k : ℝ)) * (0 : ℝ) ^ k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    rw [zero_pow hk0, mul_zero]
  rw [hsum, add_zero]

/-- Fréchet derivative of `generalizedTaylorStructure` of order `m ≥ 1` at a boundary point
`φ x = 0`. -/
theorem hasFDerivAt_generalizedTaylorStructure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {u₀Star : E → ℝ} {uStar : ℕ → E → ℝ} {φ ψ : E → ℝ} {x : E}
    (hm : 1 ≤ m) (hφ : φ x = 0) (hdφ : DifferentiableAt ℝ φ x)
    (hdu₀ : DifferentiableAt ℝ u₀Star x)
    (hcuStar : ∀ k ∈ Finset.Icc 1 m, ContinuousAt (uStar k) x) (hcψ : ContinuousAt ψ x) :
    HasFDerivAt (generalizedTaylorStructure m u₀Star uStar φ ψ)
      (fderiv ℝ u₀Star x + uStar 1 x • fderiv ℝ φ x) x := by
  have h1mem : (1 : ℕ) ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
  have hterm1 : HasFDerivAt (fun y ↦ (uStar 1 y / (Nat.factorial 1 : ℝ)) * (φ y) ^ 1)
      (uStar 1 x • fderiv ℝ φ x) x := by
    have h := hasFDerivAt_mul_of_eq_zero hdφ.hasFDerivAt hφ (hcuStar 1 h1mem)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    simp [mul_comm]
  have hrest : HasFDerivAt
      (fun y ↦ ∑ k ∈ (Finset.Icc 1 m).erase 1, (uStar k y / (Nat.factorial k : ℝ)) * (φ y) ^ k)
      (0 : E →L[ℝ] ℝ) x := by
    have hsum : HasFDerivAt
        (fun y ↦ ∑ k ∈ (Finset.Icc 1 m).erase 1, (uStar k y / (Nat.factorial k : ℝ)) * (φ y) ^ k)
        (∑ _k ∈ (Finset.Icc 1 m).erase 1, (0 : E →L[ℝ] ℝ)) x := by
      refine HasFDerivAt.fun_sum fun k hk ↦ ?_
      have hkne : k ≠ 1 := (Finset.mem_erase.mp hk).1
      have hkmem : k ∈ Finset.Icc 1 m := (Finset.mem_erase.mp hk).2
      have hk2 : 2 ≤ k := by
        have := (Finset.mem_Icc.mp hkmem).1
        omega
      have hcont : ContinuousAt (fun y ↦ uStar k y / (Nat.factorial k : ℝ)) x :=
        (hcuStar k hkmem).div_const _
      have h := hasFDerivAt_pow_mul_of_eq_zero hdφ hφ hk2 hcont
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
      exact mul_comm _ _
    simpa using hsum
  have hrem : HasFDerivAt (fun y ↦ (φ y) ^ (m + 1) * ψ y) (0 : E →L[ℝ] ℝ) x :=
    hasFDerivAt_pow_mul_of_eq_zero hdφ hφ (by omega) hcψ
  have hall := (hdu₀.hasFDerivAt.fun_add (hterm1.fun_add hrest)).fun_add hrem
  refine (hall.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · rw [generalizedTaylorStructure_def,
      ← Finset.add_sum_erase (Finset.Icc 1 m) (fun k ↦ (uStar k y / (k.factorial : ℝ)) * (φ y) ^ k)
        h1mem]
  · simp

/-- Gradient of `generalizedTaylorStructure` of order `m ≥ 1` at a boundary point `φ x = 0`. -/
theorem hasGradientAt_generalizedTaylorStructure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {m : ℕ} {u₀Star : E → ℝ} {uStar : ℕ → E → ℝ} {φ ψ : E → ℝ} {x : E}
    (hm : 1 ≤ m) (hφ : φ x = 0) (hdφ : DifferentiableAt ℝ φ x)
    (hdu₀ : DifferentiableAt ℝ u₀Star x)
    (hcuStar : ∀ k ∈ Finset.Icc 1 m, ContinuousAt (uStar k) x) (hcψ : ContinuousAt ψ x) :
    HasGradientAt (generalizedTaylorStructure m u₀Star uStar φ ψ)
      (∇ u₀Star x + uStar 1 x • ∇ φ x) x :=
  hasGradientAt_of_hasFDerivAt_add_smul
    (hasFDerivAt_generalizedTaylorStructure hm hφ hdφ hdu₀ hcuStar hcψ)

/-- In the generalized Taylor structure of order `m ≥ 1`, if `u₀Star` has vanishing inward normal
derivative along `∇ φ x` and `‖∇ φ x‖ = 1`, then the inward normal derivative of the structure
equals `uStar 1 x`. -/
theorem inner_gradient_generalizedTaylorStructure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {m : ℕ} {u₀Star : E → ℝ} {uStar : ℕ → E → ℝ} {φ ψ : E → ℝ} {x : E}
    (hm : 1 ≤ m) (hφ : φ x = 0) (hnorm : ‖∇ φ x‖ = 1) (hdφ : DifferentiableAt ℝ φ x)
    (hdu₀ : DifferentiableAt ℝ u₀Star x) (horth : ⟪∇ u₀Star x, ∇ φ x⟫_ℝ = 0)
    (hcuStar : ∀ k ∈ Finset.Icc 1 m, ContinuousAt (uStar k) x) (hcψ : ContinuousAt ψ x) :
    ⟪∇ (generalizedTaylorStructure m u₀Star uStar φ ψ) x, ∇ φ x⟫_ℝ = uStar 1 x := by
  rw [(hasGradientAt_generalizedTaylorStructure hm hφ hdφ hdu₀ hcuStar hcψ).gradient,
    inner_add_left, inner_smul_left, RCLike.conj_to_real, horth,
    real_inner_self_eq_norm_sq, hnorm]
  ring

end GeneralizedTaylorStructure

/-! ### Dirichlet, Neumann, Robin, and Clamped Solution Structures -/

section BasicBoundaryStructures

variable {E : Type*}

/-- The Dirichlet boundary solution structure `u_D(x) = g(x) + φ(x) * uTilde(x)`. -/
def dirichletStructure (g φ uTilde : E → ℝ) (x : E) : ℝ :=
  g x + φ x * uTilde x

theorem dirichletStructure_def (g φ uTilde : E → ℝ) (x : E) :
    dirichletStructure g φ uTilde x = g x + φ x * uTilde x := by rfl

/-- On the zero level set `φ x = 0`, `dirichletStructure` satisfies the exact Dirichlet
boundary condition `u_D(x) = g(x)`. -/
@[simp]
theorem dirichletStructure_eq_of_zero {g φ uTilde : E → ℝ} {x : E} (hφ : φ x = 0) :
    dirichletStructure g φ uTilde x = g x := by
  rw [dirichletStructure_def, hφ, zero_mul, add_zero]

/-- The clamped (fourth-order) homogeneous boundary solution structure
`u_cl(x) = φ(x)^2 * uTilde(x)`. -/
def clampedStructure (φ uTilde : E → ℝ) (x : E) : ℝ :=
  (φ x) ^ 2 * uTilde x

theorem clampedStructure_def (φ uTilde : E → ℝ) (x : E) :
    clampedStructure φ uTilde x = (φ x) ^ 2 * uTilde x := by rfl

/-- On the zero level set `φ x = 0`, `clampedStructure` vanishes. -/
@[simp]
theorem clampedStructure_eq_zero {φ uTilde : E → ℝ} {x : E} (hφ : φ x = 0) :
    clampedStructure φ uTilde x = 0 := by
  rw [clampedStructure_def, hφ]
  ring

end BasicBoundaryStructures

section ClampedAndRobinStructures

/-- At a boundary point `φ x = 0` where `φ` is differentiable and `uTilde` is continuous,
`clampedStructure φ uTilde` has zero Fréchet derivative. -/
theorem hasFDerivAt_clampedStructure_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ uTilde : E → ℝ} {x : E}
    (hφ : φ x = 0) (hdφ : DifferentiableAt ℝ φ x) (hcu : ContinuousAt uTilde x) :
    HasFDerivAt (clampedStructure φ uTilde) (0 : E →L[ℝ] ℝ) x :=
  (hasFDerivAt_pow_mul_of_eq_zero hdφ hφ le_rfl hcu).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- At a boundary point `φ x = 0` where `φ` is differentiable and `uTilde` is continuous,
`clampedStructure φ uTilde` has zero gradient. -/
theorem gradient_clampedStructure_eq_zero {φ uTilde : E → ℝ} {x : E}
    (hφ : φ x = 0) (hdφ : DifferentiableAt ℝ φ x) (hcu : ContinuousAt uTilde x) :
    ∇ (clampedStructure φ uTilde) x = 0 := by
  rw [TauCeti.gradient_eq_zero_iff, (hasFDerivAt_clampedStructure_zero hφ hdφ hcu).fderiv]

/-- The Neumann boundary solution structure
`u_N(x) = uTilde(x) - φ(x) * (⟪∇ φ x, ∇ uTilde x⟫_ℝ + h(x)) + φ(x)^2 * uTilde2(x)`. -/
noncomputable def neumannStructure (φ h uTilde uTilde2 : E → ℝ) (x : E) : ℝ :=
  uTilde x - φ x * (⟪∇ φ x, ∇ uTilde x⟫_ℝ + h x) + (φ x) ^ 2 * uTilde2 x

theorem neumannStructure_def (φ h uTilde uTilde2 : E → ℝ) (x : E) :
    neumannStructure φ h uTilde uTilde2 x =
      uTilde x - φ x * (⟪∇ φ x, ∇ uTilde x⟫_ℝ + h x) + (φ x) ^ 2 * uTilde2 x := by rfl

/-- On the zero level set `φ x = 0`, `neumannStructure` agrees with `uTilde`. -/
@[simp]
theorem neumannStructure_eq_of_zero {φ h uTilde uTilde2 : E → ℝ} {x : E} (hφ : φ x = 0) :
    neumannStructure φ h uTilde uTilde2 x = uTilde x := by
  rw [neumannStructure_def, hφ]
  ring

/-- The Robin boundary solution structure
`u_R(x) = uTilde(x) + φ(x) * (c(x) * uTilde(x) - ⟪∇ φ x, ∇ uTilde x⟫_ℝ - h(x)) +
φ(x)^2 * uTilde2(x)`. -/
noncomputable def robinStructure (φ c h uTilde uTilde2 : E → ℝ) (x : E) : ℝ :=
  uTilde x + φ x * (c x * uTilde x - ⟪∇ φ x, ∇ uTilde x⟫_ℝ - h x) + (φ x) ^ 2 * uTilde2 x

theorem robinStructure_def (φ c h uTilde uTilde2 : E → ℝ) (x : E) :
    robinStructure φ c h uTilde uTilde2 x =
      uTilde x + φ x * (c x * uTilde x - ⟪∇ φ x, ∇ uTilde x⟫_ℝ - h x) + (φ x) ^ 2 * uTilde2 x := by
  rfl

/-- On the zero level set `φ x = 0`, `robinStructure` agrees with `uTilde`. -/
@[simp]
theorem robinStructure_eq_of_zero {φ c h uTilde uTilde2 : E → ℝ} {x : E} (hφ : φ x = 0) :
    robinStructure φ c h uTilde uTilde2 x = uTilde x := by
  rw [robinStructure_def, hφ]
  ring

/-- The Neumann structure is the `c = 0` specialization of the Robin structure. -/
theorem neumannStructure_eq_robinStructure_zero (φ h uTilde uTilde2 : E → ℝ) (x : E) :
    neumannStructure φ h uTilde uTilde2 x =
      robinStructure φ (fun _ ↦ 0) h uTilde uTilde2 x := by
  rw [neumannStructure_def, robinStructure_def]
  ring

/-- Fréchet derivative of `robinStructure` at a boundary point `φ x = 0`. -/
theorem hasFDerivAt_robinStructure {φ c h uTilde uTilde2 : E → ℝ} {x : E}
    (hφ : φ x = 0) (hdφ : DifferentiableAt ℝ φ x) (hdu : DifferentiableAt ℝ uTilde x)
    (hcgradφ : ContinuousAt (∇ φ) x) (hcgradu : ContinuousAt (∇ uTilde) x)
    (hcc : ContinuousAt c x) (hch : ContinuousAt h x) (hcu2 : ContinuousAt uTilde2 x) :
    HasFDerivAt (robinStructure φ c h uTilde uTilde2)
      (fderiv ℝ uTilde x + (c x * uTilde x - ⟪∇ φ x, ∇ uTilde x⟫_ℝ - h x) • fderiv ℝ φ x) x := by
  have hA : ContinuousAt (fun y ↦ c y * uTilde y - ⟪∇ φ y, ∇ uTilde y⟫_ℝ - h y) x :=
    ((hcc.mul hdu.continuousAt).sub (hcgradφ.inner hcgradu)).sub hch
  have hlin := hasFDerivAt_mul_of_eq_zero hdφ.hasFDerivAt hφ hA
  have hquad := hasFDerivAt_pow_mul_of_eq_zero hdφ hφ le_rfl hcu2
  have hall := (hdu.hasFDerivAt.fun_add hlin).fun_add hquad
  refine (hall.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  simp

/-- Gradient of `robinStructure` at a boundary point `φ x = 0`. -/
theorem hasGradientAt_robinStructure {φ c h uTilde uTilde2 : E → ℝ} {x : E}
    (hφ : φ x = 0) (hdφ : DifferentiableAt ℝ φ x) (hdu : DifferentiableAt ℝ uTilde x)
    (hcgradφ : ContinuousAt (∇ φ) x) (hcgradu : ContinuousAt (∇ uTilde) x)
    (hcc : ContinuousAt c x) (hch : ContinuousAt h x) (hcu2 : ContinuousAt uTilde2 x) :
    HasGradientAt (robinStructure φ c h uTilde uTilde2)
      (∇ uTilde x + (c x * uTilde x - ⟪∇ φ x, ∇ uTilde x⟫_ℝ - h x) • ∇ φ x) x :=
  hasGradientAt_of_hasFDerivAt_add_smul
    (hasFDerivAt_robinStructure hφ hdφ hdu hcgradφ hcgradu hcc hch hcu2)

/-- Exact Robin boundary condition satisfaction for `robinStructure` at a normalized boundary
point (`φ x = 0`, `‖∇ φ x‖ = 1`) with outward unit normal `-∇ φ x`. -/
theorem robinStructure_bc {φ c h uTilde uTilde2 : E → ℝ} {x : E}
    (hφ : φ x = 0) (hdφ : DifferentiableAt ℝ φ x) (hnorm : ‖∇ φ x‖ = 1)
    (hdu : DifferentiableAt ℝ uTilde x)
    (hcgradφ : ContinuousAt (∇ φ) x) (hcgradu : ContinuousAt (∇ uTilde) x)
    (hcc : ContinuousAt c x) (hch : ContinuousAt h x) (hcu2 : ContinuousAt uTilde2 x) :
    ⟪∇ (robinStructure φ c h uTilde uTilde2) x, -∇ φ x⟫_ℝ +
        c x * robinStructure φ c h uTilde uTilde2 x = h x := by
  rw [(hasGradientAt_robinStructure hφ hdφ hdu hcgradφ hcgradu hcc hch hcu2).gradient,
    robinStructure_eq_of_zero hφ, inner_neg_right, inner_add_left, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, hnorm, real_inner_comm (∇ uTilde x) (∇ φ x)]
  ring

/-- Exact Neumann boundary condition satisfaction for `neumannStructure` at a normalized boundary
point (`φ x = 0`, `‖∇ φ x‖ = 1`) with outward unit normal `-∇ φ x`. -/
theorem neumannStructure_bc {φ h uTilde uTilde2 : E → ℝ} {x : E}
    (hφ : φ x = 0) (hdφ : DifferentiableAt ℝ φ x) (hnorm : ‖∇ φ x‖ = 1)
    (hdu : DifferentiableAt ℝ uTilde x)
    (hcgradφ : ContinuousAt (∇ φ) x) (hcgradu : ContinuousAt (∇ uTilde) x)
    (hch : ContinuousAt h x) (hcu2 : ContinuousAt uTilde2 x) :
    ⟪∇ (neumannStructure φ h uTilde uTilde2) x, -∇ φ x⟫_ℝ = h x := by
  have heq : neumannStructure φ h uTilde uTilde2 =
      robinStructure φ (fun _ ↦ 0) h uTilde uTilde2 :=
    funext (neumannStructure_eq_robinStructure_zero φ h uTilde uTilde2)
  rw [heq]
  have hbc := robinStructure_bc (c := fun _ ↦ (0 : ℝ)) hφ hdφ hnorm hdu hcgradφ hcgradu
    continuousAt_const hch hcu2
  simpa using hbc

end ClampedAndRobinStructures

/-! ### Shepard–Rvachev Transfinite Interpolation -/

section ShepardInterpolation

variable {E : Type*}

/-- Product-form Shepard–Rvachev weight numerator `∏_{j ∈ s \ {i}} φ_j(x)^{μ_j}`. -/
def shepardProductNum {ι : Type*} [DecidableEq ι] (s : Finset ι) (φ : ι → E → ℝ)
    (μ : ι → ℕ) (i : ι) (x : E) : ℝ :=
  ∏ j ∈ s.erase i, (φ j x) ^ (μ j)

theorem shepardProductNum_def {ι : Type*} [DecidableEq ι] (s : Finset ι) (φ : ι → E → ℝ)
    (μ : ι → ℕ) (i : ι) (x : E) :
    shepardProductNum s φ μ i x = ∏ j ∈ s.erase i, (φ j x) ^ (μ j) := by rfl

/-- Product-form Shepard–Rvachev transfinite weight
`w_i(x) = (∏_{j ≠ i} φ_j(x)^{μ_j}) / (∑_{k ∈ s} ∏_{j ≠ k} φ_j(x)^{μ_j})`. -/
noncomputable def shepardProductWeight {ι : Type*} [DecidableEq ι] (s : Finset ι) (φ : ι → E → ℝ)
    (μ : ι → ℕ) (i : ι) (x : E) : ℝ :=
  shepardProductNum s φ μ i x / ∑ k ∈ s, shepardProductNum s φ μ k x

theorem shepardProductWeight_def {ι : Type*} [DecidableEq ι] (s : Finset ι) (φ : ι → E → ℝ)
    (μ : ι → ℕ) (i : ι) (x : E) :
    shepardProductWeight s φ μ i x =
      shepardProductNum s φ μ i x / ∑ k ∈ s, shepardProductNum s φ μ k x := by rfl

/-- Inverse-power form of the Shepard–Rvachev weight
`φ_i(x)^{-μ_i} / ∑_{k ∈ s} φ_k(x)^{-μ_k}`. -/
noncomputable def shepardInvWeight {ι : Type*} (s : Finset ι) (φ : ι → E → ℝ)
    (μ : ι → ℕ) (i : ι) (x : E) : ℝ :=
  ((φ i x) ^ (μ i))⁻¹ / ∑ k ∈ s, ((φ k x) ^ (μ k))⁻¹

theorem shepardInvWeight_def {ι : Type*} (s : Finset ι) (φ : ι → E → ℝ)
    (μ : ι → ℕ) (i : ι) (x : E) :
    shepardInvWeight s φ μ i x =
      ((φ i x) ^ (μ i))⁻¹ / ∑ k ∈ s, ((φ k x) ^ (μ k))⁻¹ := by rfl

/-- The Shepard–Rvachev transfinite boundary interpolant `∑_{i ∈ s} w_i(x) g_i(x)`. -/
noncomputable def shepardInterpolant {ι : Type*} [DecidableEq ι] (s : Finset ι) (φ : ι → E → ℝ)
    (μ : ι → ℕ) (g : ι → E → ℝ) (x : E) : ℝ :=
  ∑ i ∈ s, shepardProductWeight s φ μ i x * g i x

theorem shepardInterpolant_def {ι : Type*} [DecidableEq ι] (s : Finset ι) (φ : ι → E → ℝ)
    (μ : ι → ℕ) (g : ι → E → ℝ) (x : E) :
    shepardInterpolant s φ μ g x = ∑ i ∈ s, shepardProductWeight s φ μ i x * g i x := by rfl

/-- Away from all boundary segments (`∀ j ∈ s, φ j x ≠ 0`), the product-form Shepard weight
equals the inverse-power Shepard weight. -/
theorem shepardProductWeight_eq_shepardInvWeight {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {φ : ι → E → ℝ} {μ : ι → ℕ} {i : ι} {x : E}
    (hi : i ∈ s) (hφ : ∀ j ∈ s, φ j x ≠ 0) :
    shepardProductWeight s φ μ i x = shepardInvWeight s φ μ i x := by
  let P : ℝ := ∏ j ∈ s, (φ j x) ^ (μ j)
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦ pow_ne_zero (μ j) (hφ j hj)
  have hnum : ∀ k ∈ s, shepardProductNum s φ μ k x = P * ((φ k x) ^ (μ k))⁻¹ := by
    intro k hk
    have hfk : (φ k x) ^ (μ k) ≠ 0 := pow_ne_zero (μ k) (hφ k hk)
    rw [shepardProductNum_def]
    have hsplit : P = (φ k x) ^ (μ k) * ∏ j ∈ s.erase k, (φ j x) ^ (μ j) :=
      (Finset.mul_prod_erase s (fun j ↦ (φ j x) ^ (μ j)) hk).symm
    rw [hsplit, mul_assoc, mul_comm (∏ j ∈ s.erase k, (φ j x) ^ (μ j)), ← mul_assoc,
      mul_inv_cancel₀ hfk, one_mul]
  rw [shepardProductWeight_def, shepardInvWeight_def, hnum i hi,
    Finset.sum_congr rfl hnum, ← Finset.mul_sum, mul_div_mul_left _ _ hP_ne]

/-- Partition of unity for Shepard–Rvachev weights whenever the denominator is nonzero. -/
theorem sum_shepardProductWeight {ι : Type*} [DecidableEq ι] {s : Finset ι} {φ : ι → E → ℝ}
    {μ : ι → ℕ} {x : E} (hden : ∑ k ∈ s, shepardProductNum s φ μ k x ≠ 0) :
    ∑ i ∈ s, shepardProductWeight s φ μ i x = 1 := by
  simp_rw [shepardProductWeight_def]
  rw [← Finset.sum_div, div_self hden]

/-- When `φ i x = 0` and `1 ≤ μ i`, every numerator `shepardProductNum s φ μ k x` with `k ≠ i`
vanishes. -/
theorem shepardProductNum_eq_zero {ι : Type*} [DecidableEq ι] {s : Finset ι} {φ : ι → E → ℝ}
    {μ : ι → ℕ} {i k : ι} {x : E}
    (hi : i ∈ s) (hki : k ≠ i) (hφi : φ i x = 0) (hμi : 1 ≤ μ i) :
    shepardProductNum s φ μ k x = 0 := by
  rw [shepardProductNum_def]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki.symm, hi⟩) ?_
  rw [hφi, zero_pow (by omega)]

/-- When `φ j x ≠ 0` for all `j ∈ s` with `j ≠ i`, the numerator `shepardProductNum s φ μ i x`
is nonzero. -/
theorem shepardProductNum_ne_zero {ι : Type*} [DecidableEq ι] {s : Finset ι} {φ : ι → E → ℝ}
    {μ : ι → ℕ} {i : ι} {x : E} (hφ : ∀ j ∈ s, j ≠ i → φ j x ≠ 0) :
    shepardProductNum s φ μ i x ≠ 0 := by
  rw [shepardProductNum_def]
  refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  have ⟨hji, hjs⟩ := Finset.mem_erase.mp hj
  exact pow_ne_zero (μ j) (hφ j hjs hji)

/-- Kronecker delta property (diagonal): `w_i(x) = 1` when `φ i x = 0`, `1 ≤ μ i`, and
`φ j x ≠ 0` for all `j ∈ s` with `j ≠ i`. -/
theorem shepardProductWeight_eq_one {ι : Type*} [DecidableEq ι] {s : Finset ι} {φ : ι → E → ℝ}
    {μ : ι → ℕ} {i : ι} {x : E}
    (hi : i ∈ s) (hφi : φ i x = 0) (hμi : 1 ≤ μ i) (hφ : ∀ j ∈ s, j ≠ i → φ j x ≠ 0) :
    shepardProductWeight s φ μ i x = 1 := by
  rw [shepardProductWeight_def, ← Finset.add_sum_erase s _ hi]
  have hrest : ∑ k ∈ s.erase i, shepardProductNum s φ μ k x = 0 :=
    Finset.sum_eq_zero fun k hk ↦
      shepardProductNum_eq_zero hi (Finset.mem_erase.mp hk).1 hφi hμi
  rw [hrest, add_zero, div_self (shepardProductNum_ne_zero hφ)]

/-- Kronecker delta property (off-diagonal): `w_k(x) = 0` for `k ≠ i` when `φ i x = 0` and
`1 ≤ μ i`. -/
theorem shepardProductWeight_eq_zero {ι : Type*} [DecidableEq ι] {s : Finset ι} {φ : ι → E → ℝ}
    {μ : ι → ℕ} {i k : ι} {x : E}
    (hi : i ∈ s) (hki : k ≠ i) (hφi : φ i x = 0) (hμi : 1 ≤ μ i) :
    shepardProductWeight s φ μ k x = 0 := by
  rw [shepardProductWeight_def, shepardProductNum_eq_zero hi hki hφi hμi, zero_div]

/-- Exact boundary value interpolation: `shepardInterpolant s φ μ g x = g i x` on segment `i`. -/
theorem shepardInterpolant_eq {ι : Type*} [DecidableEq ι] {s : Finset ι} {φ : ι → E → ℝ}
    {μ : ι → ℕ} {g : ι → E → ℝ} {i : ι} {x : E}
    (hi : i ∈ s) (hφi : φ i x = 0) (hμi : 1 ≤ μ i) (hφ : ∀ j ∈ s, j ≠ i → φ j x ≠ 0) :
    shepardInterpolant s φ μ g x = g i x := by
  rw [shepardInterpolant_def, ← Finset.add_sum_erase s _ hi,
    shepardProductWeight_eq_one hi hφi hμi hφ, one_mul]
  have hrest : ∑ k ∈ s.erase i, shepardProductWeight s φ μ k x * g k x = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [shepardProductWeight_eq_zero hi (Finset.mem_erase.mp hk).1 hφi hμi, zero_mul]
  rw [hrest, add_zero]

/-- First-order Fréchet derivative interpolation for `shepardInterpolant` on segment `i` when
`2 ≤ μ i`: the Fréchet derivative of the transfinite interpolant at `x` equals
`fderiv ℝ (g i) x`. -/
theorem hasFDerivAt_shepardInterpolant {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] {s : Finset ι} {φ : ι → E → ℝ} {μ : ι → ℕ} {g : ι → E → ℝ} {i : ι} {x : E}
    (hi : i ∈ s) (hφi : φ i x = 0) (hμi : 2 ≤ μ i)
    (hφ_ne : ∀ j ∈ s, j ≠ i → φ j x ≠ 0)
    (hdφi : DifferentiableAt ℝ (φ i) x) (hdgi : DifferentiableAt ℝ (g i) x)
    (hcφ : ∀ j ∈ s, j ≠ i → ContinuousAt (φ j) x)
    (hcg : ∀ j ∈ s, j ≠ i → ContinuousAt (g j) x) :
    HasFDerivAt (shepardInterpolant s φ μ g) (fderiv ℝ (g i) x) x := by
  have hcφ_all : ∀ j ∈ s, ContinuousAt (φ j) x := fun j hj ↦ by
    by_cases hji : j = i
    · subst hji; exact hdφi.continuousAt
    · exact hcφ j hj hji
  let S : E → ℝ := fun y ↦ ∑ k ∈ s, shepardProductNum s φ μ k y
  have hS_cont : ContinuousAt S x :=
    tendsto_finsetSum s fun k _ ↦
      tendsto_finsetProd (s.erase k) fun j hj ↦
        ((hcφ_all j (Finset.mem_erase.mp hj).2).pow (μ j)).tendsto
  have hS_eq : S x = shepardProductNum s φ μ i x := by
    dsimp only [S]
    rw [← Finset.add_sum_erase s _ hi]
    have hrest : ∑ k ∈ s.erase i, shepardProductNum s φ μ k x = 0 :=
      Finset.sum_eq_zero fun k hk ↦
        shepardProductNum_eq_zero hi (Finset.mem_erase.mp hk).1 hφi (by omega)
    rw [hrest, add_zero]
  have hS_ne : S x ≠ 0 := hS_eq.symm ▸ shepardProductNum_ne_zero hφ_ne
  have hS_ev : ∀ᶠ y in 𝓝 x, S y ≠ 0 := hS_cont.eventually_ne hS_ne
  have hterm : ∀ k ∈ s.erase i,
      HasFDerivAt (fun y ↦ shepardProductWeight s φ μ k y * (g k y - g i y))
        (0 : E →L[ℝ] ℝ) x := by
    intro k hk
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have hks : k ∈ s := (Finset.mem_erase.mp hk).2
    have hi_mem : i ∈ s.erase k := Finset.mem_erase.mpr ⟨hki.symm, hi⟩
    have hprod_cont : ContinuousAt (fun y ↦ ∏ j ∈ (s.erase k).erase i, (φ j y) ^ (μ j)) x :=
      tendsto_finsetProd _ fun j hj ↦
        ((hcφ_all j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).pow (μ j)).tendsto
    have hrest_cont : ContinuousAt
        (fun y ↦ (∏ j ∈ (s.erase k).erase i, (φ j y) ^ (μ j)) / S y * (g k y - g i y)) x :=
      (hprod_cont.div hS_cont hS_ne).mul ((hcg k hks hki).sub hdgi.continuousAt)
    have hpow := hasFDerivAt_pow_mul_of_eq_zero hdφi hφi hμi hrest_cont
    refine hpow.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [shepardProductWeight_def, shepardProductNum_def,
      ← Finset.mul_prod_erase (s.erase k) (fun j ↦ (φ j y) ^ (μ j)) hi_mem]
    dsimp only [S]
    ring
  have hsum : HasFDerivAt
      (fun y ↦ g i y + ∑ k ∈ s.erase i, shepardProductWeight s φ μ k y * (g k y - g i y))
      (fderiv ℝ (g i) x) x := by
    have h0 := HasFDerivAt.fun_sum hterm
    simpa using hdgi.hasFDerivAt.fun_add h0
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hS_ev] with y hy
  have hpu : ∑ k ∈ s, shepardProductWeight s φ μ k y = 1 := sum_shepardProductWeight hy
  have hgi : g i y = ∑ k ∈ s, shepardProductWeight s φ μ k y * g i y := by
    rw [← Finset.sum_mul, hpu, one_mul]
  have hdiff : shepardInterpolant s φ μ g y - g i y =
      ∑ k ∈ s.erase i, shepardProductWeight s φ μ k y * (g k y - g i y) := by
    calc
      shepardInterpolant s φ μ g y - g i y
          = (∑ k ∈ s, shepardProductWeight s φ μ k y * g k y) -
              ∑ k ∈ s, shepardProductWeight s φ μ k y * g i y := by
            rw [shepardInterpolant_def, ← hgi]
      _ = ∑ k ∈ s, shepardProductWeight s φ μ k y * (g k y - g i y) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k ∈ s.erase i, shepardProductWeight s φ μ k y * (g k y - g i y) := by
            rw [← Finset.add_sum_erase s _ hi, sub_self, mul_zero, zero_add]
  linarith

/-- Pointwise Fréchet derivative equality
`fderiv ℝ (shepardInterpolant s φ μ g) x = fderiv ℝ (g i) x` on segment `i` when `2 ≤ μ i`. -/
theorem fderiv_shepardInterpolant {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] {s : Finset ι} {φ : ι → E → ℝ} {μ : ι → ℕ} {g : ι → E → ℝ} {i : ι} {x : E}
    (hi : i ∈ s) (hφi : φ i x = 0) (hμi : 2 ≤ μ i)
    (hφ_ne : ∀ j ∈ s, j ≠ i → φ j x ≠ 0)
    (hdφi : DifferentiableAt ℝ (φ i) x) (hdgi : DifferentiableAt ℝ (g i) x)
    (hcφ : ∀ j ∈ s, j ≠ i → ContinuousAt (φ j) x)
    (hcg : ∀ j ∈ s, j ≠ i → ContinuousAt (g j) x) :
    fderiv ℝ (shepardInterpolant s φ μ g) x = fderiv ℝ (g i) x :=
  (hasFDerivAt_shepardInterpolant hi hφi hμi hφ_ne hdφi hdgi hcφ hcg).fderiv

end ShepardInterpolation

/-! ### Mixed Dirichlet–Robin Solution Structures -/

section MixedBoundaryStructures

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Approach I mixed Dirichlet–Robin solution structure: the Robin structure applied to a
composite ADF `φ` with free function restricted to the Dirichlet structure `g + φ₁ * uTilde1`. -/
noncomputable def mixedBCApproachI (φ φ₁ g c h uTilde1 uTilde2 : E → ℝ) (x : E) : ℝ :=
  robinStructure φ c h (dirichletStructure g φ₁ uTilde1) uTilde2 x

theorem mixedBCApproachI_def (φ φ₁ g c h uTilde1 uTilde2 : E → ℝ) (x : E) :
    mixedBCApproachI φ φ₁ g c h uTilde1 uTilde2 x =
      robinStructure φ c h (dirichletStructure g φ₁ uTilde1) uTilde2 x := by rfl

/-- Exact Dirichlet boundary satisfaction of `mixedBCApproachI` where `φ x = 0` and `φ₁ x = 0`. -/
theorem mixedBCApproachI_dirichlet {φ φ₁ g c h uTilde1 uTilde2 : E → ℝ} {x : E}
    (hφ : φ x = 0) (hφ₁ : φ₁ x = 0) :
    mixedBCApproachI φ φ₁ g c h uTilde1 uTilde2 x = g x := by
  rw [mixedBCApproachI_def, robinStructure_eq_of_zero hφ, dirichletStructure_eq_of_zero hφ₁]

/-- Exact Robin boundary satisfaction of `mixedBCApproachI` at a normalized boundary point
(`φ x = 0`, `‖∇ φ x‖ = 1`) with outward unit normal `-∇ φ x`. -/
theorem mixedBCApproachI_robin {φ φ₁ g c h uTilde1 uTilde2 : E → ℝ} {x : E}
    (hφ : φ x = 0) (hdφ : DifferentiableAt ℝ φ x) (hnorm : ‖∇ φ x‖ = 1)
    (hdu : DifferentiableAt ℝ (dirichletStructure g φ₁ uTilde1) x)
    (hcgradφ : ContinuousAt (∇ φ) x)
    (hcgradu : ContinuousAt (∇ (dirichletStructure g φ₁ uTilde1)) x)
    (hcc : ContinuousAt c x) (hch : ContinuousAt h x) (hcu2 : ContinuousAt uTilde2 x) :
    ⟪∇ (mixedBCApproachI φ φ₁ g c h uTilde1 uTilde2) x, -∇ φ x⟫_ℝ +
        c x * mixedBCApproachI φ φ₁ g c h uTilde1 uTilde2 x = h x :=
  robinStructure_bc hφ hdφ hnorm hdu hcgradφ hcgradu hcc hch hcu2

/-- Approach II mixed Dirichlet–Robin solution structure: the transfinite rational blend
`(φ₂(x)^2 * u₁(x) + φ₁(x) * u₂(x)) / (φ₁(x) + φ₂(x)^2)` of the Dirichlet structure `u₁` and
the Robin structure `u₂`. -/
noncomputable def mixedBCApproachII (φ₁ φ₂ g c h uTilde1 uTilde2 uTilde3 : E → ℝ) (x : E) : ℝ :=
  ((φ₂ x) ^ 2 * dirichletStructure g φ₁ uTilde1 x +
      φ₁ x * robinStructure φ₂ c h uTilde2 uTilde3 x) /
    (φ₁ x + (φ₂ x) ^ 2)

theorem mixedBCApproachII_def (φ₁ φ₂ g c h uTilde1 uTilde2 uTilde3 : E → ℝ) (x : E) :
    mixedBCApproachII φ₁ φ₂ g c h uTilde1 uTilde2 uTilde3 x =
      ((φ₂ x) ^ 2 * dirichletStructure g φ₁ uTilde1 x +
          φ₁ x * robinStructure φ₂ c h uTilde2 uTilde3 x) /
        (φ₁ x + (φ₂ x) ^ 2) := by rfl

/-- Exact Dirichlet boundary satisfaction of `mixedBCApproachII` on `Γ₁`
(`φ₁ x = 0`, `φ₂ x ≠ 0`). -/
theorem mixedBCApproachII_dirichlet {φ₁ φ₂ g c h uTilde1 uTilde2 uTilde3 : E → ℝ} {x : E}
    (hφ₁ : φ₁ x = 0) (hφ₂ : φ₂ x ≠ 0) :
    mixedBCApproachII φ₁ φ₂ g c h uTilde1 uTilde2 uTilde3 x = g x := by
  rw [mixedBCApproachII_def, hφ₁, zero_mul, add_zero, zero_add,
    dirichletStructure_eq_of_zero hφ₁, mul_div_cancel_left₀ _ (pow_ne_zero 2 hφ₂)]

/-- On `Γ₂` (`φ₂ x = 0`, `φ₁ x ≠ 0`), `mixedBCApproachII` agrees with the Robin structure `u₂`. -/
theorem mixedBCApproachII_eq_u₂ {φ₁ φ₂ g c h uTilde1 uTilde2 uTilde3 : E → ℝ} {x : E}
    (hφ₂ : φ₂ x = 0) (hφ₁ : φ₁ x ≠ 0) :
    mixedBCApproachII φ₁ φ₂ g c h uTilde1 uTilde2 uTilde3 x =
      robinStructure φ₂ c h uTilde2 uTilde3 x := by
  rw [mixedBCApproachII_def, hφ₂]
  simp [hφ₁]

/-- On `Γ₂` (`φ₂ x = 0`, `φ₁ x ≠ 0`), the Fréchet derivative of `mixedBCApproachII` coincides
with the Fréchet derivative of the Robin structure `u₂`. -/
theorem hasFDerivAt_mixedBCApproachII_robin {φ₁ φ₂ g c h uTilde1 uTilde2 uTilde3 : E → ℝ} {x : E}
    (hφ₂ : φ₂ x = 0) (hφ₁ : φ₁ x ≠ 0) (hdφ₂ : DifferentiableAt ℝ φ₂ x)
    (hcφ₁ : ContinuousAt φ₁ x) (hcg : ContinuousAt g x) (hcu₁ : ContinuousAt uTilde1 x)
    (hdu₂ : DifferentiableAt ℝ (robinStructure φ₂ c h uTilde2 uTilde3) x) :
    HasFDerivAt (mixedBCApproachII φ₁ φ₂ g c h uTilde1 uTilde2 uTilde3)
      (fderiv ℝ (robinStructure φ₂ c h uTilde2 uTilde3) x) x := by
  let u₁ : E → ℝ := dirichletStructure g φ₁ uTilde1
  let u₂ : E → ℝ := robinStructure φ₂ c h uTilde2 uTilde3
  have hcu1 : ContinuousAt u₁ x := hcg.add (hcφ₁.mul hcu₁)
  have hden_cont : ContinuousAt (fun y ↦ φ₁ y + (φ₂ y) ^ 2) x :=
    hcφ₁.add (hdφ₂.continuousAt.pow 2)
  have hden_ne : φ₁ x + (φ₂ x) ^ 2 ≠ 0 := by simpa [hφ₂] using hφ₁
  have hden_ev : ∀ᶠ y in 𝓝 x, φ₁ y + (φ₂ y) ^ 2 ≠ 0 := hden_cont.eventually_ne hden_ne
  have hquot_cont : ContinuousAt (fun y ↦ (u₁ y - u₂ y) / (φ₁ y + (φ₂ y) ^ 2)) x :=
    (hcu1.sub hdu₂.continuousAt).div hden_cont hden_ne
  have hpert : HasFDerivAt
      (fun y ↦ (φ₂ y) ^ 2 * ((u₁ y - u₂ y) / (φ₁ y + (φ₂ y) ^ 2))) (0 : E →L[ℝ] ℝ) x :=
    hasFDerivAt_pow_mul_of_eq_zero hdφ₂ hφ₂ le_rfl hquot_cont
  have hsum : HasFDerivAt
      (fun y ↦ u₂ y + (φ₂ y) ^ 2 * ((u₁ y - u₂ y) / (φ₁ y + (φ₂ y) ^ 2)))
      (fderiv ℝ u₂ x) x := by
    simpa using hdu₂.hasFDerivAt.fun_add hpert
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hden_ev] with y hy
  rw [mixedBCApproachII_def]
  field_simp [hy]
  ring

/-- Exact Robin boundary satisfaction of `mixedBCApproachII` on `Γ₂` (`φ₂ x = 0`, `φ₁ x ≠ 0`,
`‖∇ φ₂ x‖ = 1`) with outward unit normal `-∇ φ₂ x`. -/
theorem mixedBCApproachII_robin {φ₁ φ₂ g c h uTilde1 uTilde2 uTilde3 : E → ℝ} {x : E}
    (hφ₂ : φ₂ x = 0) (hφ₁ : φ₁ x ≠ 0) (hdφ₂ : DifferentiableAt ℝ φ₂ x) (hnorm : ‖∇ φ₂ x‖ = 1)
    (hcφ₁ : ContinuousAt φ₁ x) (hcg : ContinuousAt g x) (hcu₁ : ContinuousAt uTilde1 x)
    (hdu₂ : DifferentiableAt ℝ uTilde2 x)
    (hcgradφ₂ : ContinuousAt (∇ φ₂) x) (hcgradu₂ : ContinuousAt (∇ uTilde2) x)
    (hcc : ContinuousAt c x) (hch : ContinuousAt h x) (hcu₃ : ContinuousAt uTilde3 x) :
    ⟪∇ (mixedBCApproachII φ₁ φ₂ g c h uTilde1 uTilde2 uTilde3) x, -∇ φ₂ x⟫_ℝ +
        c x * mixedBCApproachII φ₁ φ₂ g c h uTilde1 uTilde2 uTilde3 x = h x := by
  have hdu₂_rob : DifferentiableAt ℝ (robinStructure φ₂ c h uTilde2 uTilde3) x :=
    (hasFDerivAt_robinStructure hφ₂ hdφ₂ hdu₂ hcgradφ₂ hcgradu₂ hcc hch hcu₃).differentiableAt
  have hf := hasFDerivAt_mixedBCApproachII_robin hφ₂ hφ₁ hdφ₂ hcφ₁ hcg hcu₁ hdu₂_rob
  have hgrad_eq : ∇ (mixedBCApproachII φ₁ φ₂ g c h uTilde1 uTilde2 uTilde3) x =
      ∇ (robinStructure φ₂ c h uTilde2 uTilde3) x := by
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [toDual_gradient, toDual_gradient, hf.fderiv]
  rw [hgrad_eq, mixedBCApproachII_eq_u₂ hφ₂ hφ₁]
  exact robinStructure_bc hφ₂ hdφ₂ hnorm hdu₂ hcgradφ₂ hcgradu₂ hcc hch hcu₃

end MixedBoundaryStructures

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on `ℝ` (`φ(x) = x`, `g(x) = 1`, `c(x) = 2`, `h(x) = 3`) simultaneously
verifying exact Dirichlet evaluation, exact Robin boundary condition satisfaction, and normal
derivative annihilation of the Rvachev normalizer on a function with nonzero gradient. -/
private theorem exists_robinStructure_bc_witness :
    ∃ (φ g c h uTilde uTilde2 u : ℝ → ℝ) (x : ℝ),
      φ x = 0 ∧ ‖∇ φ x‖ = 1 ∧ ∇ u x ≠ 0 ∧
      dirichletStructure g φ uTilde x = g x ∧
      ⟪∇ (robinStructure φ c h uTilde uTilde2) x, -∇ φ x⟫_ℝ +
          c x * robinStructure φ c h uTilde uTilde2 x = h x ∧
      ⟪∇ (rvachevNormalizer u φ) x, ∇ φ x⟫_ℝ = 0 := by
  refine ⟨id, fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ 3, fun _ ↦ 1, id, fun t ↦ t + 1, 0, ?_⟩
  have hgrad_id : ∇ (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) :=
    gradient_eq fun t ↦ (hasDerivAt_id t).hasGradientAt'
  have hgrad_uTilde : ∇ (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ (0 : ℝ) :=
    gradient_eq fun t ↦ (hasDerivAt_const t (1 : ℝ)).hasGradientAt'
  have hgrad_u : HasGradientAt (fun t : ℝ ↦ t + 1) (1 : ℝ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).add_const (1 : ℝ)).hasGradientAt'
  have hnorm : ‖∇ (id : ℝ → ℝ) 0‖ = 1 := by simp [hgrad_id]
  have hcgrad_id : ContinuousAt (∇ (id : ℝ → ℝ)) 0 := by
    rw [hgrad_id]; exact continuousAt_const
  have hcgrad_uTilde : ContinuousAt (∇ (fun _ : ℝ ↦ (1 : ℝ))) 0 := by
    rw [hgrad_uTilde]; exact continuousAt_const
  refine ⟨rfl, hnorm, by rw [hgrad_u.gradient]; norm_num, dirichletStructure_eq_of_zero rfl, ?_, ?_⟩
  · exact robinStructure_bc rfl differentiableAt_id hnorm (differentiableAt_const 1)
      hcgrad_id hcgrad_uTilde continuousAt_const continuousAt_const continuousAt_id
  · exact inner_gradient_rvachevNormalizer_inward rfl hnorm differentiableAt_id hcgrad_id
      hgrad_u.differentiableAt

/-- Sharpness witness showing that the first-order normalization hypothesis `‖∇ φ x‖ = 1` in
`robinStructure_bc` cannot be dropped: for `φ(x) = 2x`, `c(x) = 2`, `h(x) = 3`, `uTilde(x) = 1`,
`uTilde2(x) = 0` at `x = 0`, we have `φ 0 = 0` and `‖∇ φ 0‖ = 2 ≠ 1`, and the Robin boundary
residual fails to equal `h 0` both along `-∇ φ 0` and along the unit outward normal `-1`. -/
private theorem exists_robinStructure_bc_ne_of_norm_gradient_ne_one :
    ∃ (φ c h uTilde uTilde2 : ℝ → ℝ) (x : ℝ),
      φ x = 0 ∧ ‖∇ φ x‖ ≠ 1 ∧
      ⟪∇ (robinStructure φ c h uTilde uTilde2) x, -∇ φ x⟫_ℝ +
          c x * robinStructure φ c h uTilde uTilde2 x ≠ h x ∧
      ⟪∇ (robinStructure φ c h uTilde uTilde2) x, -(‖∇ φ x‖⁻¹ • ∇ φ x)⟫_ℝ +
          c x * robinStructure φ c h uTilde uTilde2 x ≠ h x := by
  let φ : ℝ → ℝ := fun t ↦ 2 * t
  let c : ℝ → ℝ := fun _ ↦ 2
  let h : ℝ → ℝ := fun _ ↦ 3
  let uTilde : ℝ → ℝ := fun _ ↦ 1
  let uTilde2 : ℝ → ℝ := fun _ ↦ 0
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hgradφ_all : ∇ φ = fun _ ↦ (2 : ℝ) :=
    gradient_eq fun t ↦
      (by simpa using (hasDerivAt_id t).const_mul (2 : ℝ) : HasDerivAt φ 2 t).hasGradientAt'
  have hgradu_all : ∇ uTilde = fun _ ↦ (0 : ℝ) :=
    gradient_eq fun t ↦ (hasDerivAt_const t (1 : ℝ)).hasGradientAt'
  have hdφ : DifferentiableAt ℝ φ 0 := differentiableAt_id.const_mul 2
  have hgrad_rob := hasGradientAt_robinStructure (φ := φ) (c := c) (h := h)
    (uTilde := uTilde) (uTilde2 := uTilde2) (x := 0) hφ0 hdφ (differentiableAt_const 1)
    (by rw [hgradφ_all]; exact continuousAt_const)
    (by rw [hgradu_all]; exact continuousAt_const)
    continuousAt_const continuousAt_const continuousAt_const
  refine ⟨φ, c, h, uTilde, uTilde2, 0, hφ0, ?_, ?_, ?_⟩
  · rw [hgradφ_all]
    norm_num
  · rw [hgrad_rob.gradient, robinStructure_eq_of_zero hφ0, hgradφ_all, hgradu_all]
    norm_num [c, h, uTilde]
  · rw [hgrad_rob.gradient, robinStructure_eq_of_zero hφ0, hgradφ_all, hgradu_all]
    norm_num [c, h, uTilde]

end Witnesses

end PaperLib.Rvachev
