/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.GradientFlow.HilbertSubdifferential
public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Variational.BrezisChainRule
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Yosida Approximation, Scalar Domination Transfer, and Interior Coercivity

On a real Hilbert space `H`, the Yosida approximation
`yosidaApprox φ τ x = τ⁻¹ • (x - prox_{τ φ}(x))` of a proper, lower semicontinuous functional
`φ : H → EReal` with convex real epigraph is the `τ⁻¹`-Lipschitz monotone gradient of the
Moreau–Yosida envelope `moreauEnvelope φ τ`, taking values in
`subdifferential (innerₗ H) φ (proximalMap φ τ x)` and dominated in norm by every subgradient at
`x`.

For scalar potentials `φ, ψ : ℝ → EReal` normalized by `0 ≤ φ, ψ` and `φ 0 = ψ 0 = 0`, affine
domination between the minimal-norm subgradients `|∂°φ| ≤ ϱ |∂°ψ| + c₀` (`1 ≤ ϱ`, `0 ≤ c₀`)
transfers verbatim to the Yosida approximations `|yosidaApprox φ τ r| ≤ ϱ |yosidaApprox ψ τ r| + c₀`
for every `τ > 0` and `r ∈ ℝ` (Colli–Fukao), together with its two-sided equivalence form. Whenever
`m₀` lies in the interior of the effective domain `{r : ℝ | φ r ≠ ⊤}` and `φ` is bounded below,
both `∂φ` and `yosidaApprox φ τ` satisfy the uniform Gilardi–Miranville–Schimperna coercivity bound
`δ₀ |ξ| - c₁ ≤ ξ (r - m₀)`. Alongside quadratic growth bounds for primitives of Lipschitz
perturbations, the module supplies concrete double-well potential witnesses (zero, quartic,
indicator of `[-1, 1]`, and logarithmic) and sharpness counterexamples for the lower-bound and
`1 ≤ ϱ` hypotheses.

## Main declarations

* `TauCeti.yosidaApprox`, `TauCeti.yosidaApprox_def`, `TauCeti.yosidaApprox_apply`,
  `TauCeti.yosidaApprox_zero_param`: Hilbert-space Yosida approximation operator.
* `TauCeti.yosidaApprox_mem_subdifferential_proximalMap`,
  `TauCeti.norm_yosidaApprox_le_of_mem_subdifferential`,
  `TauCeti.norm_yosidaApprox_le_norm_minimalSubgradient`, `TauCeti.lipschitzWith_yosidaApprox`,
  `TauCeti.inner_yosidaApprox_sub_nonneg`, `TauCeti.monotone_proximalMap_real`,
  `TauCeti.monotone_yosidaApprox_real`, `TauCeti.hasDerivAt_moreauEnvelope_real`: subdifferential
  inclusion, norm domination, Lipschitz continuity, monotonicity, and scalar derivative identity.
* `TauCeti.moreauEnvelope_nonneg_of_nonneg`, `TauCeti.proximalMap_zero_of_nonneg`,
  `TauCeti.moreauEnvelope_zero_of_nonneg`, `TauCeti.yosidaApprox_zero_of_nonneg`,
  `TauCeti.inner_yosidaApprox_nonneg_of_nonneg`, `TauCeti.mul_yosidaApprox_nonneg_real`,
  `TauCeti.proximalMap_nonneg_and_le_of_nonneg`, `TauCeti.proximalMap_ge_and_nonpos_of_nonpos`:
  normalization and sign-preservation properties for nonnegative potentials vanishing at `0`.
* `TauCeti.abs_yosidaApprox_le_mul_add` and `TauCeti.abs_yosidaApprox_two_sided_bounds`:
  Colli–Fukao scalar Yosida domination transfer and two-sided equivalence transfer.
* `TauCeti.exists_pos_coercive_subdifferential_of_mem_interior`,
  `TauCeti.exists_pos_coercive_subdifferential_of_nonneg`, and
  `TauCeti.exists_pos_coercive_subdifferential_of_mem_interior_domSubdifferential`:
  Gilardi–Miranville–Schimperna interior coercivity for subdifferentials and Yosida approximations.
* `TauCeti.realPrimitive`, `TauCeti.realPrimitive_def`, `TauCeti.realPrimitive_zero`,
  `TauCeti.hasDerivAt_realPrimitive`, `TauCeti.abs_realPrimitive_le_of_lipschitzWith`,
  `TauCeti.abs_realPrimitive_le_of_lipschitzWith_young`, and
  `TauCeti.abs_realPrimitive_le_of_lipschitzWith_pos`: primitive of a Lipschitz map and quadratic
  growth bounds.
* `TauCeti.logDoubleWellPotential`, `TauCeti.isProper_zero_ereal`,
  `TauCeti.subdifferential_zero_ereal`, `TauCeti.isProper_quartic_ereal`,
  `TauCeti.subdifferential_quartic_ereal`, `TauCeti.zero_mem_interior_dom_erealIndicator_Icc`,
  `TauCeti.isProper_logDoubleWellPotential`, `TauCeti.lowerSemicontinuous_logDoubleWellPotential`,
  `TauCeti.convex_epigraph_logDoubleWellPotential`,
  `TauCeti.subdifferential_logDoubleWellPotential`,
  `TauCeti.exists_interior_dom_not_coercive_without_lower_bound`, and
  `TauCeti.exists_yosida_domination_failure_of_lt_one`: canonical double-well potentials and
  sharpness counterexamples.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

/-! ### Yosida approximation operator -/

section YosidaApproxDef

variable {H : Type*} [NormedAddCommGroup H] [Module ℝ H]

/-- The *Yosida approximation* `(τ : ℝ)⁻¹ • (x - proximalMap φ τ x)` of an extended-real
functional `φ : H → EReal` with regularization parameter `τ : ℝ≥0`. -/
def yosidaApprox (φ : H → EReal) (τ : ℝ≥0) (x : H) : H :=
  (τ : ℝ)⁻¹ • (x - proximalMap φ τ x)

/-- Function-level defining formula for `yosidaApprox`. -/
theorem yosidaApprox_def (φ : H → EReal) (τ : ℝ≥0) :
    yosidaApprox φ τ = fun x ↦ (τ : ℝ)⁻¹ • (x - proximalMap φ τ x) := (rfl)

/-- Pointwise evaluation formula for `yosidaApprox`. -/
@[simp, grind =]
theorem yosidaApprox_apply (φ : H → EReal) (τ : ℝ≥0) (x : H) :
    yosidaApprox φ τ x = (τ : ℝ)⁻¹ • (x - proximalMap φ τ x) := (rfl)

/-- At parameter `τ = 0`, the Yosida approximation vanishes identically. -/
theorem yosidaApprox_zero_param (φ : H → EReal) (x : H) : yosidaApprox φ 0 x = 0 := by simp

end YosidaApproxDef

section YosidaHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal} {τ : ℝ≥0}

/-- On a Hilbert space `H`, `yosidaApprox φ τ x` belongs to
`subdifferential (innerₗ H) φ (proximalMap φ τ x)`. -/
theorem yosidaApprox_mem_subdifferential_proximalMap (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hτ : 0 < τ) (x : H) :
    yosidaApprox φ τ x ∈ subdifferential (innerₗ H) φ (proximalMap φ τ x) :=
  smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hτ x

/-- On a Hilbert space `H`, the norm of `yosidaApprox φ τ x` is bounded above by the norm of any
subgradient `ξ ∈ subdifferential (innerₗ H) φ x`. -/
theorem norm_yosidaApprox_le_of_mem_subdifferential (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hτ : 0 < τ) {x ξ : H} (hξ : ξ ∈ subdifferential (innerₗ H) φ x) :
    ‖yosidaApprox φ τ x‖ ≤ ‖ξ‖ :=
  norm_smul_sub_proximalMap_le_of_mem_subdifferential hφ hconv hlsc hτ hξ

/-- On a Hilbert space `H`, whenever `subdifferential (innerₗ H) φ x` is nonempty,
`‖yosidaApprox φ τ x‖ ≤ ‖minimalSubgradient 0 φ x‖`. -/
theorem norm_yosidaApprox_le_norm_minimalSubgradient (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {x : H} (hx : (subdifferential (innerₗ H) φ x).Nonempty) (hτ : 0 < τ) :
    ‖yosidaApprox φ τ x‖ ≤ ‖minimalSubgradient 0 φ x‖ :=
  norm_yosida_le_norm_minimalSubgradient hφ hconv hlsc hx hτ

/-- On a Hilbert space `H`, `yosidaApprox φ τ` is `τ⁻¹`-Lipschitz. -/
theorem lipschitzWith_yosidaApprox (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hτ : 0 < τ) : LipschitzWith τ⁻¹ (yosidaApprox φ τ) :=
  lipschitzWith_smul_sub_proximalMap hφ hconv hlsc hτ

/-- Monotonicity of `yosidaApprox φ τ` on a Hilbert space `H`:
`0 ≤ ⟪yosidaApprox φ τ x - yosidaApprox φ τ y, x - y⟫` for all `x y : H`. -/
theorem inner_yosidaApprox_sub_nonneg (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hτ : 0 < τ) (x y : H) :
    0 ≤ ⟪yosidaApprox φ τ x - yosidaApprox φ τ y, x - y⟫ := by
  have hnn : 0 ≤ ⟪(x - proximalMap φ τ x) - (y - proximalMap φ τ y), x - y⟫ :=
    (sq_nonneg _).trans (norm_sub_proximalMap_sub_sq_le_inner hφ hconv hlsc hτ x y)
  rw [yosidaApprox_apply, yosidaApprox_apply, ← smul_sub, real_inner_smul_left]
  exact mul_nonneg (inv_nonneg.2 (NNReal.coe_nonneg τ)) hnn

/-- If `∀ y, 0 ≤ φ y`, then `0 ≤ moreauEnvelope φ τ x` for every `x : H` and `0 < τ`. -/
theorem moreauEnvelope_nonneg_of_nonneg (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hnonneg : ∀ y, 0 ≤ φ y) (hτ : 0 < τ) (x : H) : 0 ≤ moreauEnvelope φ τ x := by
  rw [moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hτ x]
  exact add_nonneg (EReal.toReal_nonneg (hnonneg _)) (by positivity)

/-- If `∀ y, 0 ≤ φ y` and `φ 0 = 0`, then `proximalMap φ τ 0 = 0`. -/
theorem proximalMap_zero_of_nonneg (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hnonneg : ∀ y, 0 ≤ φ y) (hzero : φ 0 = 0) (hτ : 0 < τ) : proximalMap φ τ 0 = 0 :=
  (proximalMap_eq_self_iff_forall_le hφ hconv hlsc hτ 0).2 fun z ↦ hzero.symm ▸ hnonneg z

/-- If `∀ y, 0 ≤ φ y` and `φ 0 = 0`, then `moreauEnvelope φ τ 0 = 0`. -/
theorem moreauEnvelope_zero_of_nonneg (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hnonneg : ∀ y, 0 ≤ φ y) (hzero : φ 0 = 0) (hτ : 0 < τ) : moreauEnvelope φ τ 0 = 0 := by
  rw [moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hτ 0,
    proximalMap_zero_of_nonneg hφ hconv hlsc hnonneg hzero hτ, hzero]; simp

/-- If `∀ y, 0 ≤ φ y` and `φ 0 = 0`, then `yosidaApprox φ τ 0 = 0`. -/
theorem yosidaApprox_zero_of_nonneg (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hnonneg : ∀ y, 0 ≤ φ y) (hzero : φ 0 = 0) (hτ : 0 < τ) : yosidaApprox φ τ 0 = 0 := by
  rw [yosidaApprox_apply, proximalMap_zero_of_nonneg hφ hconv hlsc hnonneg hzero hτ, sub_self,
    smul_zero]

/-- If `∀ y, 0 ≤ φ y` and `φ 0 = 0`, then `0 ≤ ⟪yosidaApprox φ τ x, x⟫` for every `x : H`. -/
theorem inner_yosidaApprox_nonneg_of_nonneg (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hnonneg : ∀ y, 0 ≤ φ y) (hzero : φ 0 = 0) (hτ : 0 < τ) (x : H) :
    0 ≤ ⟪yosidaApprox φ τ x, x⟫ := by
  have h := inner_yosidaApprox_sub_nonneg hφ hconv hlsc hτ x 0
  rwa [yosidaApprox_zero_of_nonneg hφ hconv hlsc hnonneg hzero hτ, sub_zero, sub_zero] at h

end YosidaHilbert

section YosidaReal

variable {φ : ℝ → EReal} {τ : ℝ≥0}

/-- On `ℝ`, `proximalMap φ τ` is monotone. -/
theorem monotone_proximalMap_real (hφ : IsProper φ)
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hτ : 0 < τ) : Monotone (proximalMap φ τ) := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hnn : 0 ≤ (y - x) * (proximalMap φ τ y - proximalMap φ τ x) := by
    simpa only [RCLike.inner_apply, conj_trivial] using
      (sq_nonneg _).trans (norm_proximalMap_sub_sq_le_inner hφ hconv hlsc hτ y x)
  linarith [nonneg_of_mul_nonneg_right hnn (sub_pos.2 hlt)]

/-- On `ℝ`, `yosidaApprox φ τ` is monotone. -/
theorem monotone_yosidaApprox_real (hφ : IsProper φ)
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hτ : 0 < τ) : Monotone (yosidaApprox φ τ) := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  have h := inner_yosidaApprox_sub_nonneg hφ hconv hlsc hτ y x
  simp only [RCLike.inner_apply, conj_trivial] at h
  linarith [nonneg_of_mul_nonneg_right h (sub_pos.2 hlt)]

/-- On `ℝ`, `moreauEnvelope φ τ` has scalar derivative `yosidaApprox φ τ r` at every `r : ℝ`. -/
theorem hasDerivAt_moreauEnvelope_real (hφ : IsProper φ)
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hτ : 0 < τ) (r : ℝ) : HasDerivAt (moreauEnvelope φ τ) (yosidaApprox φ τ r) r := by
  simpa only [InnerProductSpace.toDual_apply_apply, RCLike.inner_apply, conj_trivial, one_mul,
    yosidaApprox_apply] using
    (hasGradientAt_moreauEnvelope hφ hconv hlsc hτ r).hasFDerivAt.hasDerivAt

/-- On `ℝ`, if `∀ y, 0 ≤ φ y` and `φ 0 = 0`, then `0 ≤ r * yosidaApprox φ τ r` for all `r : ℝ`. -/
theorem mul_yosidaApprox_nonneg_real (hφ : IsProper φ)
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hnonneg : ∀ y, 0 ≤ φ y) (hzero : φ 0 = 0) (hτ : 0 < τ) (r : ℝ) :
    0 ≤ r * yosidaApprox φ τ r := by
  simpa only [RCLike.inner_apply, conj_trivial] using
    inner_yosidaApprox_nonneg_of_nonneg hφ hconv hlsc hnonneg hzero hτ r

/-- On `ℝ`, if `∀ y, 0 ≤ φ y` and `φ 0 = 0`, then `0 ≤ r` implies `0 ≤ yosidaApprox φ τ r`. -/
theorem yosidaApprox_nonneg_of_nonneg_real (hφ : IsProper φ)
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hnonneg : ∀ y, 0 ≤ φ y) (hzero : φ 0 = 0) (hτ : 0 < τ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ yosidaApprox φ τ r := by
  simpa only [yosidaApprox_zero_of_nonneg hφ hconv hlsc hnonneg hzero hτ] using
    monotone_yosidaApprox_real hφ hconv hlsc hτ hr

/-- On `ℝ`, if `∀ y, 0 ≤ φ y` and `φ 0 = 0`, then `r ≤ 0` implies `yosidaApprox φ τ r ≤ 0`. -/
theorem yosidaApprox_nonpos_of_nonpos_real (hφ : IsProper φ)
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hnonneg : ∀ y, 0 ≤ φ y) (hzero : φ 0 = 0) (hτ : 0 < τ) {r : ℝ} (hr : r ≤ 0) :
    yosidaApprox φ τ r ≤ 0 := by
  simpa only [yosidaApprox_zero_of_nonneg hφ hconv hlsc hnonneg hzero hτ] using
    monotone_yosidaApprox_real hφ hconv hlsc hτ hr

/-- On `ℝ`, if `∀ y, 0 ≤ φ y` and `φ 0 = 0`, then `0 ≤ r` implies
`0 ≤ proximalMap φ τ r ∧ proximalMap φ τ r ≤ r`. -/
theorem proximalMap_nonneg_and_le_of_nonneg (hφ : IsProper φ)
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hnonneg : ∀ y, 0 ≤ φ y) (hzero : φ 0 = 0) (hτ : 0 < τ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ proximalMap φ τ r ∧ proximalMap φ τ r ≤ r := by
  have hp0 : 0 ≤ proximalMap φ τ r := by
    simpa only [proximalMap_zero_of_nonneg hφ hconv hlsc hnonneg hzero hτ] using
      monotone_proximalMap_real hφ hconv hlsc hτ hr
  have hy0 := yosidaApprox_nonneg_of_nonneg_real hφ hconv hlsc hnonneg hzero hτ hr
  rw [yosidaApprox_apply, smul_eq_mul] at hy0
  exact ⟨hp0, by linarith [nonneg_of_mul_nonneg_right hy0 (inv_pos.2 (NNReal.coe_pos.2 hτ))]⟩

/-- On `ℝ`, if `∀ y, 0 ≤ φ y` and `φ 0 = 0`, then `r ≤ 0` implies
`r ≤ proximalMap φ τ r ∧ proximalMap φ τ r ≤ 0`. -/
theorem proximalMap_ge_and_nonpos_of_nonpos (hφ : IsProper φ)
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hnonneg : ∀ y, 0 ≤ φ y) (hzero : φ 0 = 0) (hτ : 0 < τ) {r : ℝ} (hr : r ≤ 0) :
    r ≤ proximalMap φ τ r ∧ proximalMap φ τ r ≤ 0 := by
  have hp0 : proximalMap φ τ r ≤ 0 := by
    simpa only [proximalMap_zero_of_nonneg hφ hconv hlsc hnonneg hzero hτ] using
      monotone_proximalMap_real hφ hconv hlsc hτ hr
  have hy0 := yosidaApprox_nonpos_of_nonpos_real hφ hconv hlsc hnonneg hzero hτ hr
  rw [yosidaApprox_apply, smul_eq_mul] at hy0
  exact ⟨by linarith [nonpos_of_mul_nonpos_right hy0 (inv_pos.2 (NNReal.coe_pos.2 hτ))], hp0⟩

end YosidaReal

/-! ### Scalar Yosida domination transfer (Colli–Fukao) -/

section YosidaDominationTransfer

/-- **Colli–Fukao scalar Yosida domination transfer.** Let `φ, ψ : ℝ → EReal` be proper, lower
semicontinuous functionals with convex real epigraphs satisfying `0 ≤ φ, ψ` and `φ 0 = ψ 0 = 0`.
If `D(∂ψ) ⊆ D(∂φ)` and `|∂°φ(r)| ≤ ϱ |∂°ψ(r)| + c₀` for all `r ∈ D(∂ψ)` with `1 ≤ ϱ` and `0 ≤ c₀`,
then for every `0 < τ` and every `r : ℝ`,
`|yosidaApprox φ τ r| ≤ ϱ * |yosidaApprox ψ τ r| + c₀`. -/
theorem abs_yosidaApprox_le_mul_add {φ ψ : ℝ → EReal}
    (hφ : IsProper φ) (hconvφ : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2})
    (hlscφ : LowerSemicontinuous φ) (hφ_nn : ∀ r, 0 ≤ φ r) (hφ_zero : φ 0 = 0)
    (hψ : IsProper ψ) (hconvψ : Convex ℝ {p : ℝ × ℝ | ψ p.1 ≤ p.2})
    (hlscψ : LowerSemicontinuous ψ) (hψ_nn : ∀ r, 0 ≤ ψ r) (hψ_zero : ψ 0 = 0)
    {ϱ c₀ : ℝ} (hϱ : 1 ≤ ϱ) (hc₀ : 0 ≤ c₀)
    (hdom : ∀ r, (subdifferential (innerₗ ℝ) ψ r).Nonempty →
      (subdifferential (innerₗ ℝ) φ r).Nonempty)
    (hbound : ∀ r, (subdifferential (innerₗ ℝ) ψ r).Nonempty →
      |minimalSubgradient 0 φ r| ≤ ϱ * |minimalSubgradient 0 ψ r| + c₀)
    {τ : ℝ≥0} (hτ : 0 < τ) (r : ℝ) :
    |yosidaApprox φ τ r| ≤ ϱ * |yosidaApprox ψ τ r| + c₀ := by
  have hτ_inv : (0 : ℝ) < (τ : ℝ)⁻¹ := inv_pos.2 (NNReal.coe_pos.2 hτ)
  set p := proximalMap φ τ r; set q := proximalMap ψ τ r
  set y := yosidaApprox φ τ r; set z := yosidaApprox ψ τ r
  have hy_mem := yosidaApprox_mem_subdifferential_proximalMap hφ hconvφ hlscφ hτ r
  have hz_mem := yosidaApprox_mem_subdifferential_proximalMap hψ hconvψ hlscψ hτ r
  have hq_ψ : (subdifferential (innerₗ ℝ) ψ q).Nonempty := ⟨z, hz_mem⟩
  have hq_φ : (subdifferential (innerₗ ℝ) φ q).Nonempty := hdom q hq_ψ
  have hw_mem : minimalSubgradient 0 φ q ∈ subdifferential (innerₗ ℝ) φ q := by
    rw [← strongSubdifferential_zero]
    exact minimalSubgradient_mem (by rwa [strongSubdifferential_zero])
  have hv_le : |minimalSubgradient 0 ψ q| ≤ |z| := by
    simpa only [Real.norm_eq_abs] using
      norm_minimalSubgradient_le (lam := 0) (φ := ψ) (x := q) (v := z)
        (by rwa [strongSubdifferential_zero])
  have hw_bound : |minimalSubgradient 0 φ q| ≤ ϱ * |z| + c₀ :=
    (hbound q hq_ψ).trans (by nlinarith [hϱ])
  have hϱ_nn : 0 ≤ ϱ := by linarith
  rcases le_total 0 r with hr | hr
  · have hy_nn := yosidaApprox_nonneg_of_nonneg_real hφ hconvφ hlscφ hφ_nn hφ_zero hτ hr
    have hz_nn := yosidaApprox_nonneg_of_nonneg_real hψ hconvψ hlscψ hψ_nn hψ_zero hτ hr
    rw [abs_of_nonneg hy_nn, abs_of_nonneg hz_nn]
    rcases le_or_gt q p with hqp | hpq
    · have hyz : y ≤ z := by
        simp only [y, z, yosidaApprox_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (by linarith) hτ_inv.le
      nlinarith
    · have hmono := apply_le_apply_of_mem_subdifferential (innerₗ ℝ) hy_mem hw_mem
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at hmono
      have hdiff : 0 ≤ minimalSubgradient 0 φ q - y :=
        nonneg_of_mul_nonneg_left (by linarith) (sub_pos.2 hpq)
      exact (le_trans (by linarith) (le_abs_self _)).trans
        (by rwa [abs_of_nonneg hz_nn] at hw_bound)
  · have hy_np := yosidaApprox_nonpos_of_nonpos_real hφ hconvφ hlscφ hφ_nn hφ_zero hτ hr
    have hz_np := yosidaApprox_nonpos_of_nonpos_real hψ hconvψ hlscψ hψ_nn hψ_zero hτ hr
    rw [abs_of_nonpos hy_np, abs_of_nonpos hz_np]
    rcases le_or_gt p q with hpq | hqp
    · have hzy : z ≤ y := by
        simp only [y, z, yosidaApprox_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (by linarith) hτ_inv.le
      nlinarith
    · have hmono := apply_le_apply_of_mem_subdifferential (innerₗ ℝ) hw_mem hy_mem
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at hmono
      have hdiff : 0 ≤ y - minimalSubgradient 0 φ q :=
        nonneg_of_mul_nonneg_left (by linarith) (sub_pos.2 hqp)
      have hny : -y ≤ |minimalSubgradient 0 φ q| := by
        linarith [neg_le_abs (minimalSubgradient 0 φ q)]
      exact hny.trans (by rwa [abs_of_nonpos hz_np] at hw_bound)

/-- **Two-sided Yosida domination transfer.** If `φ, ψ : ℝ → EReal` are proper, lower
semicontinuous, convex-epigraph, nonnegative, vanish at `0`, have the same subdifferential domain,
and satisfy the two-sided minimal-section equivalence with `1 ≤ C`,
`(1 / C) |∂°ψ(r)| - C ≤ |∂°φ(r)| ≤ C (|∂°ψ(r)| + 1)`, then for every `0 < τ` and `r : ℝ`,
`|yosidaApprox φ τ r| ≤ C * |yosidaApprox ψ τ r| + C` and
`(1 / C) * |yosidaApprox ψ τ r| - C ≤ |yosidaApprox φ τ r|`. -/
theorem abs_yosidaApprox_two_sided_bounds {φ ψ : ℝ → EReal}
    (hφ : IsProper φ) (hconvφ : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2})
    (hlscφ : LowerSemicontinuous φ) (hφ_nn : ∀ r, 0 ≤ φ r) (hφ_zero : φ 0 = 0)
    (hψ : IsProper ψ) (hconvψ : Convex ℝ {p : ℝ × ℝ | ψ p.1 ≤ p.2})
    (hlscψ : LowerSemicontinuous ψ) (hψ_nn : ∀ r, 0 ≤ ψ r) (hψ_zero : ψ 0 = 0)
    {C : ℝ} (hC : 1 ≤ C)
    (hdom : ∀ r, (subdifferential (innerₗ ℝ) φ r).Nonempty ↔
      (subdifferential (innerₗ ℝ) ψ r).Nonempty)
    (hbound : ∀ r, (subdifferential (innerₗ ℝ) φ r).Nonempty →
      (1 / C) * |minimalSubgradient 0 ψ r| - C ≤ |minimalSubgradient 0 φ r| ∧
        |minimalSubgradient 0 φ r| ≤ C * (|minimalSubgradient 0 ψ r| + 1))
    {τ : ℝ≥0} (hτ : 0 < τ) (r : ℝ) :
    |yosidaApprox φ τ r| ≤ C * |yosidaApprox ψ τ r| + C ∧
      (1 / C) * |yosidaApprox ψ τ r| - C ≤ |yosidaApprox φ τ r| := by
  have hC_pos : 0 < C := by linarith
  have hupper : |yosidaApprox φ τ r| ≤ C * |yosidaApprox ψ τ r| + C :=
    abs_yosidaApprox_le_mul_add hφ hconvφ hlscφ hφ_nn hφ_zero
      hψ hconvψ hlscψ hψ_nn hψ_zero hC hC_pos.le (fun s hs ↦ (hdom s).2 hs)
      (fun s hs ↦ by linarith [(hbound s ((hdom s).2 hs)).2]) hτ r
  have hlower_raw : |yosidaApprox ψ τ r| ≤ C * |yosidaApprox φ τ r| + C ^ 2 := by
    refine abs_yosidaApprox_le_mul_add hψ hconvψ hlscψ hψ_nn hψ_zero
      hφ hconvφ hlscφ hφ_nn hφ_zero hC (sq_nonneg C) (fun s hs ↦ (hdom s).1 hs) ?_ hτ r
    intro s hs
    have hmul := mul_le_mul_of_nonneg_left (hbound s hs).1 hC_pos.le
    have hcancel : C * ((1 / C) * |minimalSubgradient 0 ψ s| - C) =
        |minimalSubgradient 0 ψ s| - C ^ 2 := by field_simp
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hlower_raw (inv_pos.2 hC_pos).le
  have h1 : C⁻¹ * (C * |yosidaApprox φ τ r| + C ^ 2) = |yosidaApprox φ τ r| + C := by field_simp
  have h2 : C⁻¹ * |yosidaApprox ψ τ r| = (1 / C) * |yosidaApprox ψ τ r| := by ring
  exact ⟨hupper, by linarith⟩

end YosidaDominationTransfer

/-! ### Gilardi–Miranville–Schimperna interior coercivity -/

section InteriorCoercivity

/-- **Gilardi–Miranville–Schimperna interior coercivity.** Let `φ : ℝ → EReal` be proper, lower
semicontinuous, convex-epigraph, and bounded below by `B : ℝ`. If `m₀` lies in the interior of
the effective domain `{r : ℝ | φ r ≠ ⊤}`, then there exist `δ₀ > 0` and `c₁ ≥ 0` (independent of
`r`, `ξ`, and `τ > 0`) such that:
1. `δ₀ * |ξ| - c₁ ≤ ξ * (r - m₀)` for every `r : ℝ` and `ξ ∈ subdifferential (innerₗ ℝ) φ r`, and
2. `δ₀ * |yosidaApprox φ τ r| - c₁ ≤ yosidaApprox φ τ r * (r - m₀)` for every `0 < τ` and `r : ℝ`.
-/
theorem exists_pos_coercive_subdifferential_of_mem_interior {φ : ℝ → EReal} {B m₀ : ℝ}
    (hφ : IsProper φ) (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (hB : ∀ r, (B : EReal) ≤ φ r)
    (hm₀ : m₀ ∈ interior {r : ℝ | φ r ≠ ⊤}) :
    ∃ δ₀ > 0, ∃ c₁ ≥ 0,
      (∀ r ξ : ℝ, ξ ∈ subdifferential (innerₗ ℝ) φ r →
        δ₀ * |ξ| - c₁ ≤ ξ * (r - m₀)) ∧
      (∀ τ : ℝ≥0, 0 < τ → ∀ r : ℝ,
        δ₀ * |yosidaApprox φ τ r| - c₁ ≤ yosidaApprox φ τ r * (r - m₀)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hm₀)
  set δ₀ := ε / 2
  have hδ₀ : 0 < δ₀ := half_pos hε
  have hδ₀_lt : δ₀ < ε := half_lt_self hε
  have hplus_ne_top : φ (m₀ + δ₀) ≠ ⊤ :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ₀]; exact hδ₀_lt)
  have hminus_ne_top : φ (m₀ - δ₀) ≠ ⊤ :=
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ₀]
      exact hδ₀_lt)
  set M := max (φ (m₀ + δ₀)).toReal (φ (m₀ - δ₀)).toReal
  set c₁ := max (M - B) 0
  have hsub_coerc : ∀ r ξ : ℝ, ξ ∈ subdifferential (innerₗ ℝ) φ r →
      δ₀ * |ξ| - c₁ ≤ ξ * (r - m₀) := by
    intro r ξ hξ
    have hB_le : B ≤ (φ r).toReal := by
      have hBr := hB r
      rwa [← EReal.coe_toReal (ne_top_of_mem_subdifferential (innerₗ ℝ) hξ)
        (ne_bot_of_mem_subdifferential (innerₗ ℝ) hξ), EReal.coe_le_coe_iff] at hBr
    have h1 := toReal_add_le_toReal_of_mem_subdifferential (innerₗ ℝ) hξ hplus_ne_top
    have h2 := toReal_add_le_toReal_of_mem_subdifferential (innerₗ ℝ) hξ hminus_ne_top
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at h1 h2
    have hM1 : (φ (m₀ + δ₀)).toReal ≤ M := le_max_left _ _
    have hM2 : (φ (m₀ - δ₀)).toReal ≤ M := le_max_right _ _
    have hMc : M - B ≤ c₁ := le_max_left _ _
    rcases le_total 0 ξ with hξ_nn | hξ_np
    · rw [abs_of_nonneg hξ_nn]; linarith
    · rw [abs_of_nonpos hξ_np]; linarith
  refine ⟨δ₀, hδ₀, c₁, le_max_right _ _, hsub_coerc, fun τ hτ r ↦ ?_⟩
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ
  set p := proximalMap φ τ r
  set y := yosidaApprox φ τ r
  have hp_coerc := hsub_coerc p y (yosidaApprox_mem_subdifferential_proximalMap hφ hconv hlsc hτ r)
  have h1 : (τ : ℝ) * y = r - p := by
    simp only [y, yosidaApprox_apply, smul_eq_mul, p]
    exact mul_inv_cancel_left₀ hτ_pos.ne' (r - proximalMap φ τ r)
  have hquad : 0 ≤ (τ : ℝ) * y ^ 2 := mul_nonneg hτ_pos.le (sq_nonneg y)
  have hexp : y * (r - m₀) = y * (p - m₀) + (τ : ℝ) * y ^ 2 := by
    rw [show r - m₀ = (p - m₀) + (τ : ℝ) * y by linarith]; ring
  linarith

/-- Specialization of `exists_pos_coercive_subdifferential_of_mem_interior` to nonnegative
potentials `∀ r, 0 ≤ φ r`. -/
theorem exists_pos_coercive_subdifferential_of_nonneg {φ : ℝ → EReal} {m₀ : ℝ}
    (hφ : IsProper φ) (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (hnonneg : ∀ r, 0 ≤ φ r)
    (hm₀ : m₀ ∈ interior {r : ℝ | φ r ≠ ⊤}) :
    ∃ δ₀ > 0, ∃ c₁ ≥ 0,
      (∀ r ξ : ℝ, ξ ∈ subdifferential (innerₗ ℝ) φ r →
        δ₀ * |ξ| - c₁ ≤ ξ * (r - m₀)) ∧
      (∀ τ : ℝ≥0, 0 < τ → ∀ r : ℝ,
        δ₀ * |yosidaApprox φ τ r| - c₁ ≤ yosidaApprox φ τ r * (r - m₀)) :=
  exists_pos_coercive_subdifferential_of_mem_interior (B := 0) hφ hconv hlsc
    (fun r ↦ by simpa using hnonneg r) hm₀

/-- Corollary of `exists_pos_coercive_subdifferential_of_mem_interior` when `m₀` lies in the
interior of the subdifferential domain `{r : ℝ | (subdifferential (innerₗ ℝ) φ r).Nonempty}`. -/
theorem exists_pos_coercive_subdifferential_of_mem_interior_domSubdifferential
    {φ : ℝ → EReal} {B m₀ : ℝ}
    (hφ : IsProper φ) (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (hB : ∀ r, (B : EReal) ≤ φ r)
    (hm₀ : m₀ ∈ interior {r : ℝ | (subdifferential (innerₗ ℝ) φ r).Nonempty}) :
    ∃ δ₀ > 0, ∃ c₁ ≥ 0,
      (∀ r ξ : ℝ, ξ ∈ subdifferential (innerₗ ℝ) φ r →
        δ₀ * |ξ| - c₁ ≤ ξ * (r - m₀)) ∧
      (∀ τ : ℝ≥0, 0 < τ → ∀ r : ℝ,
        δ₀ * |yosidaApprox φ τ r| - c₁ ≤ yosidaApprox φ τ r * (r - m₀)) := by
  have hsub : {r : ℝ | (subdifferential (innerₗ ℝ) φ r).Nonempty} ⊆ {r : ℝ | φ r ≠ ⊤} :=
    fun _ ⟨_, hξ⟩ ↦ ne_top_of_mem_subdifferential (innerₗ ℝ) hξ
  exact exists_pos_coercive_subdifferential_of_mem_interior hφ hconv hlsc hB
    (interior_mono hsub hm₀)

end InteriorCoercivity

/-! ### Lipschitz primitive quadratic bounds -/

section LipschitzPrimitive

/-- The *normalized real primitive* `r ↦ ∫ s in 0..r, π s` of a scalar function `π : ℝ → ℝ`. -/
def realPrimitive (π : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, π s

/-- Defining formula for `realPrimitive`. -/
theorem realPrimitive_def (π : ℝ → ℝ) (r : ℝ) :
    realPrimitive π r = ∫ s in (0 : ℝ)..r, π s := (rfl)

/-- `realPrimitive π` vanishes at `0`. -/
@[simp, grind =]
theorem realPrimitive_zero (π : ℝ → ℝ) : realPrimitive π 0 = 0 :=
  intervalIntegral.integral_same

/-- If `π : ℝ → ℝ` is continuous, then `realPrimitive π` has derivative `π r` at every `r : ℝ`. -/
theorem hasDerivAt_realPrimitive {π : ℝ → ℝ} (hπ : Continuous π) (r : ℝ) :
    HasDerivAt (realPrimitive π) (π r) r :=
  intervalIntegral.integral_hasDerivAt_right (hπ.intervalIntegrable 0 r)
    (hπ.stronglyMeasurableAtFilter _ _) hπ.continuousAt

/-- **Quadratic growth bound for the primitive of a Lipschitz function.** If `LipschitzWith L π`,
then `|realPrimitive π r| ≤ (L : ℝ) / 2 * r ^ 2 + |π 0| * |r|` for every `r : ℝ`. -/
theorem abs_realPrimitive_le_of_lipschitzWith {π : ℝ → ℝ} {L : ℝ≥0}
    (hπ : LipschitzWith L π) (r : ℝ) :
    |realPrimitive π r| ≤ (L : ℝ) / 2 * r ^ 2 + |π 0| * |r| := by
  have hcont : Continuous π := hπ.continuous
  have hbound : ∀ s : ℝ, |π s| ≤ (L : ℝ) * |s| + |π 0| := fun s ↦ by
    have hlip := hπ.dist_le_mul s 0
    simp only [Real.dist_eq, sub_zero] at hlip
    calc |π s| = |(π s - π 0) + π 0| := by ring_nf
      _ ≤ |π s - π 0| + |π 0| := abs_add_le _ _
      _ ≤ (L : ℝ) * |s| + |π 0| := by linarith
  have hid : ∀ a b : ℝ, ∫ s in a..b, s = b ^ 2 / 2 - a ^ 2 / 2 := fun a b ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ s ^ 2 / 2)
      (fun s _ ↦ by simpa using (hasDerivAt_pow 2 s).div_const 2)
      (continuous_id.intervalIntegrable a b)
  rw [realPrimitive_def]
  rcases le_total 0 r with hr | hr
  · have hint1 : IntervalIntegrable (fun s : ℝ ↦ (L : ℝ) * s) MeasureTheory.volume 0 r :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 r
    have hint2 : IntervalIntegrable (fun _ : ℝ ↦ |π 0|) MeasureTheory.volume 0 r :=
      continuous_const.intervalIntegrable 0 r
    have hmono : ∫ s in (0 : ℝ)..r, |π s| ≤ ∫ s in (0 : ℝ)..r, ((L : ℝ) * s + |π 0|) :=
      intervalIntegral.integral_mono_on hr (hcont.abs.intervalIntegrable 0 r) (hint1.add hint2)
        fun s hs ↦ by simpa only [abs_of_nonneg hs.1] using hbound s
    have hcalc : ∫ s in (0 : ℝ)..r, ((L : ℝ) * s + |π 0|) = (L : ℝ) / 2 * r ^ 2 + |π 0| * |r| := by
      rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
        hid 0 r, intervalIntegral.integral_const, smul_eq_mul, abs_of_nonneg hr]; ring
    exact (intervalIntegral.abs_integral_le_integral_abs hr).trans (hmono.trans_eq hcalc)
  · rw [intervalIntegral.integral_symm, abs_neg]
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ (L : ℝ) * (-s)) MeasureTheory.volume r 0 :=
      (continuous_const.mul continuous_neg).intervalIntegrable r 0
    have hint2 : IntervalIntegrable (fun _ : ℝ ↦ |π 0|) MeasureTheory.volume r 0 :=
      continuous_const.intervalIntegrable r 0
    have hmono : ∫ s in r..(0 : ℝ), |π s| ≤ ∫ s in r..(0 : ℝ), ((L : ℝ) * (-s) + |π 0|) :=
      intervalIntegral.integral_mono_on hr (hcont.abs.intervalIntegrable r 0) (hint1.add hint2)
        fun s hs ↦ by simpa only [abs_of_nonpos hs.2] using hbound s
    have hcalc : ∫ s in r..(0 : ℝ), ((L : ℝ) * (-s) + |π 0|) =
        (L : ℝ) / 2 * r ^ 2 + |π 0| * |r| := by
      rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_neg, hid r 0, intervalIntegral.integral_const, smul_eq_mul,
        abs_of_nonpos hr]; ring
    exact (intervalIntegral.abs_integral_le_integral_abs hr).trans (hmono.trans_eq hcalc)

/-- Young-inequality form of `abs_realPrimitive_le_of_lipschitzWith`: for any `0 < η`,
`|realPrimitive π r| ≤ ((L : ℝ) / 2 + η) * r ^ 2 + |π 0| ^ 2 / (4 * η)`. -/
theorem abs_realPrimitive_le_of_lipschitzWith_young {π : ℝ → ℝ} {L : ℝ≥0}
    (hπ : LipschitzWith L π) {η : ℝ} (hη : 0 < η) (r : ℝ) :
    |realPrimitive π r| ≤ ((L : ℝ) / 2 + η) * r ^ 2 + |π 0| ^ 2 / (4 * η) := by
  have hbase := abs_realPrimitive_le_of_lipschitzWith hπ r
  have hsq : 0 ≤ (2 * η * |r| - |π 0|) ^ 2 / (4 * η) := by positivity
  have hid : (2 * η * |r| - |π 0|) ^ 2 / (4 * η) =
      η * r ^ 2 - |π 0| * |r| + |π 0| ^ 2 / (4 * η) := by
    field_simp; rw [← sq_abs r]; ring
  linarith

/-- Positive-Lipschitz specialization of `abs_realPrimitive_le_of_lipschitzWith`: if `0 < L`,
then `|realPrimitive π r| ≤ (L : ℝ) * r ^ 2 + |π 0| ^ 2 / (2 * (L : ℝ))`. -/
theorem abs_realPrimitive_le_of_lipschitzWith_pos {π : ℝ → ℝ} {L : ℝ≥0}
    (hπ : LipschitzWith L π) (hL : 0 < L) (r : ℝ) :
    |realPrimitive π r| ≤ (L : ℝ) * r ^ 2 + |π 0| ^ 2 / (2 * (L : ℝ)) := by
  have h := abs_realPrimitive_le_of_lipschitzWith_young hπ (half_pos (NNReal.coe_pos.2 hL)) r
  rwa [show (L : ℝ) / 2 + (L : ℝ) / 2 = (L : ℝ) by ring,
    show 4 * ((L : ℝ) / 2) = 2 * (L : ℝ) by ring] at h

end LipschitzPrimitive

/-! ### Concrete double-well potentials and sharpness counterexamples -/

section ConcretePotentials

private lemma eq_of_hasDerivAt_of_mem_subdifferential {φ : ℝ → EReal} {f : ℝ → ℝ} {r d ξ : ℝ}
    (hfin : ∀ᶠ s in 𝓝 r, φ s ≠ ⊤) (heq : ∀ᶠ s in 𝓝 r, (φ s).toReal = f s)
    (hderiv : HasDerivAt f d r) (hξ : ξ ∈ subdifferential (innerₗ ℝ) φ r) : ξ = d := by
  have hderiv_φ : HasDerivAt (fun s ↦ (φ s).toReal) d r := hderiv.congr_of_eventuallyEq heq
  have huniq := (hasDerivAt_comp_toReal_of_mem_subdifferential (hasDerivAt_id r) hfin
    hderiv_φ.differentiableAt hξ).unique hderiv_φ
  simpa only [RCLike.inner_apply, conj_trivial, mul_one] using huniq

private lemma convex_epigraph_of_convexOn_coe {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) :
    Convex ℝ {p : ℝ × ℝ | (f p.1 : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hle := hf.2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
  simp only [smul_eq_mul] at hle; nlinarith

/-- The zero potential `fun _ : ℝ ↦ (0 : EReal)` is proper. -/
theorem isProper_zero_ereal : IsProper (fun _ : ℝ ↦ (0 : EReal)) := isProper_coe (fun _ ↦ 0)

/-- The zero potential `fun _ : ℝ ↦ (0 : EReal)` is lower semicontinuous. -/
theorem lowerSemicontinuous_zero_ereal : LowerSemicontinuous (fun _ : ℝ ↦ (0 : EReal)) :=
  lowerSemicontinuous_const

/-- The zero potential `fun _ : ℝ ↦ (0 : EReal)` has convex real epigraph. -/
theorem convex_epigraph_zero_ereal : Convex ℝ {p : ℝ × ℝ | (0 : EReal) ≤ p.2} :=
  convex_epigraph_of_convexOn_coe (convexOn_const 0 convex_univ)

/-- The subdifferential of `fun _ : ℝ ↦ (0 : EReal)` at every `r : ℝ` is `{0}`. -/
theorem subdifferential_zero_ereal (r : ℝ) :
    subdifferential (innerₗ ℝ) (fun _ : ℝ ↦ (0 : EReal)) r = {0} := by
  ext ξ; rw [mem_singleton_iff]
  refine ⟨fun hξ ↦ eq_of_hasDerivAt_of_mem_subdifferential
      (Eventually.of_forall fun _ ↦ EReal.coe_ne_top 0)
      (Eventually.of_forall fun _ ↦ EReal.toReal_zero) (hasDerivAt_const r 0) hξ, ?_⟩
  rintro rfl; rw [mem_subdifferential_iff]
  exact ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0, fun y ↦ by simp⟩

/-- The quartic potential `fun r : ℝ ↦ ((r ^ 4 / 4 : ℝ) : EReal)` is proper. -/
theorem isProper_quartic_ereal : IsProper (fun r : ℝ ↦ ((r ^ 4 / 4 : ℝ) : EReal)) :=
  isProper_coe (fun r ↦ r ^ 4 / 4)

/-- The quartic potential `fun r : ℝ ↦ ((r ^ 4 / 4 : ℝ) : EReal)` is lower semicontinuous. -/
theorem lowerSemicontinuous_quartic_ereal :
    LowerSemicontinuous (fun r : ℝ ↦ ((r ^ 4 / 4 : ℝ) : EReal)) :=
  (continuous_coe_real_ereal.comp ((continuous_pow 4).div_const 4)).lowerSemicontinuous

/-- The quartic potential `fun r : ℝ ↦ ((r ^ 4 / 4 : ℝ) : EReal)` has convex real epigraph. -/
theorem convex_epigraph_quartic_ereal :
    Convex ℝ {p : ℝ × ℝ | ((p.1 ^ 4 / 4 : ℝ) : EReal) ≤ p.2} := by
  have hconv4 : ConvexOn ℝ univ (fun r : ℝ ↦ r ^ 4) := (show Even 4 by decide).convexOn_pow
  exact convex_epigraph_of_convexOn_coe (f := fun r ↦ r ^ 4 / 4)
    ((hconv4.smul (by norm_num : (0 : ℝ) ≤ 4⁻¹)).congr fun r _ ↦ by simp only [smul_eq_mul]; ring)

/-- The subdifferential of `fun r : ℝ ↦ ((r ^ 4 / 4 : ℝ) : EReal)` at every `r : ℝ` is `{r ^ 3}`.
-/
theorem subdifferential_quartic_ereal (r : ℝ) :
    subdifferential (innerₗ ℝ) (fun s : ℝ ↦ ((s ^ 4 / 4 : ℝ) : EReal)) r = {r ^ 3} := by
  ext ξ; rw [mem_singleton_iff]
  refine ⟨fun hξ ↦ eq_of_hasDerivAt_of_mem_subdifferential
      (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
      (Eventually.of_forall fun _ ↦ EReal.toReal_coe _)
      (by simpa using (hasDerivAt_pow 4 r).div_const 4) hξ, ?_⟩
  rintro rfl; rw [mem_subdifferential_coe_iff]; intro y
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
  have hid : y ^ 4 / 4 - (r ^ 4 / 4 + (y - r) * r ^ 3) =
      (y - r) ^ 2 * ((y + r) ^ 2 + 2 * r ^ 2) / 4 := by ring
  linarith [show (0 : ℝ) ≤ (y - r) ^ 2 * ((y + r) ^ 2 + 2 * r ^ 2) / 4 by positivity]

/-- The indicator functional `erealIndicator (Icc (-1 : ℝ) 1)` is proper, lower semicontinuous,
convex-epigraph, nonnegative, vanishes at `0`, and contains `0` in the interior of its effective
domain. -/
theorem zero_mem_interior_dom_erealIndicator_Icc :
    IsProper (erealIndicator (Icc (-1 : ℝ) 1)) ∧
      Convex ℝ {p : ℝ × ℝ | erealIndicator (Icc (-1 : ℝ) 1) p.1 ≤ p.2} ∧
      LowerSemicontinuous (erealIndicator (Icc (-1 : ℝ) 1)) ∧
      (∀ r : ℝ, 0 ≤ erealIndicator (Icc (-1 : ℝ) 1) r) ∧
      erealIndicator (Icc (-1 : ℝ) 1) 0 = 0 ∧
      (0 : ℝ) ∈ interior {r : ℝ | erealIndicator (Icc (-1 : ℝ) 1) r ≠ ⊤} := by
  refine ⟨isProper_erealIndicator_iff.2 ⟨0, by norm_num⟩,
    convex_epigraph_erealIndicator_iff.2 (convex_Icc (-1) 1),
    lowerSemicontinuous_erealIndicator_iff.2 isClosed_Icc,
    erealIndicator_nonneg _, erealIndicator_of_mem (by norm_num), ?_⟩
  have hdom : {r : ℝ | erealIndicator (Icc (-1 : ℝ) 1) r ≠ ⊤} = Icc (-1 : ℝ) 1 := by ext r; simp
  rw [hdom, interior_Icc]; norm_num

/-- The convex *logarithmic double-well potential*
`r ↦ (1 + r) log (1 + r) + (1 - r) log (1 - r)` on `[-1, 1]` (with `0 * log 0 = 0`) and `⊤`
outside `[-1, 1]`. -/
def logDoubleWellPotential (r : ℝ) : EReal :=
  if r ∈ Icc (-1 : ℝ) 1 then
    (((1 + r) * Real.log (1 + r) + (1 - r) * Real.log (1 - r) : ℝ) : EReal)
  else ⊤

/-- Defining formula for `logDoubleWellPotential`. -/
theorem logDoubleWellPotential_def (r : ℝ) :
    logDoubleWellPotential r =
      if r ∈ Icc (-1 : ℝ) 1 then
        (((1 + r) * Real.log (1 + r) + (1 - r) * Real.log (1 - r) : ℝ) : EReal)
      else ⊤ := (rfl)

/-- Evaluation of `logDoubleWellPotential` on `[-1, 1]`. -/
@[simp, grind =]
theorem logDoubleWellPotential_of_mem_Icc {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) :
    logDoubleWellPotential r =
      (((1 + r) * Real.log (1 + r) + (1 - r) * Real.log (1 - r) : ℝ) : EReal) := by
  rw [logDoubleWellPotential_def]; exact ite_eq_left hr

/-- Evaluation of `logDoubleWellPotential` outside `[-1, 1]`. -/
@[simp, grind =]
theorem logDoubleWellPotential_of_notMem_Icc {r : ℝ} (hr : r ∉ Icc (-1 : ℝ) 1) :
    logDoubleWellPotential r = ⊤ := by
  rw [logDoubleWellPotential_def]; exact ite_eq_right hr

/-- `logDoubleWellPotential` vanishes at `0`. -/
theorem logDoubleWellPotential_zero : logDoubleWellPotential 0 = 0 := by simp

private lemma mul_log_sub_mul_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    b * Real.log a - b * Real.log b ≤ a - b := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp [ha.le]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb_pos)
    rw [Real.log_div ha.ne' hb_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hb_pos.le
    have hcancel : b * (a / b - 1) = a - b := by field_simp
    linarith

/-- `logDoubleWellPotential` is nonnegative everywhere on `ℝ`. -/
theorem logDoubleWellPotential_nonneg (r : ℝ) : 0 ≤ logDoubleWellPotential r := by
  by_cases hr : r ∈ Icc (-1 : ℝ) 1
  · rw [logDoubleWellPotential_of_mem_Icc hr, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    have h1 := mul_log_sub_mul_log_le (a := 1) (b := 1 + r) zero_lt_one (by linarith [hr.1])
    have h2 := mul_log_sub_mul_log_le (a := 1) (b := 1 - r) zero_lt_one (by linarith [hr.2])
    simp only [Real.log_one, mul_zero, zero_sub] at h1 h2
    linarith
  · rw [logDoubleWellPotential_of_notMem_Icc hr]; exact le_top

/-- `logDoubleWellPotential` is proper. -/
theorem isProper_logDoubleWellPotential : IsProper logDoubleWellPotential :=
  isProper_ite ⟨0, by norm_num⟩ _

/-- `logDoubleWellPotential` is lower semicontinuous on `ℝ`. -/
theorem lowerSemicontinuous_logDoubleWellPotential :
    LowerSemicontinuous logDoubleWellPotential := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  set f : ℝ → ℝ := fun r ↦ (1 + r) * Real.log (1 + r) + (1 - r) * Real.log (1 - r)
  have hf : Continuous f :=
    (Real.continuous_mul_log.comp (continuous_const.add continuous_id)).add
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))
  intro c
  induction c using EReal.rec with
  | bot =>
    have hpre : logDoubleWellPotential ⁻¹' Iic ⊥ = ∅ := by
      ext r
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, le_bot_iff]
      exact isProper_logDoubleWellPotential.ne_bot r
    exact hpre ▸ isClosed_empty
  | top =>
    exact (show logDoubleWellPotential ⁻¹' Iic ⊤ = univ by ext r; simp) ▸ isClosed_univ
  | coe a =>
    have hpre : logDoubleWellPotential ⁻¹' Iic (a : EReal) = Icc (-1 : ℝ) 1 ∩ {r | f r ≤ a} := by
      ext r
      simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_ofPred_eq]
      by_cases hr : r ∈ Icc (-1 : ℝ) 1
      · rw [logDoubleWellPotential_of_mem_Icc hr, EReal.coe_le_coe_iff]; simp only [hr, true_and, f]
      · rw [logDoubleWellPotential_of_notMem_Icc hr]
        simp only [top_le_iff, EReal.coe_ne_top, hr, false_and]
    exact hpre ▸ isClosed_Icc.inter (isClosed_le hf continuous_const)

/-- `logDoubleWellPotential` has convex real epigraph. -/
theorem convex_epigraph_logDoubleWellPotential :
    Convex ℝ {p : ℝ × ℝ | logDoubleWellPotential p.1 ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp₁ hp₂ ⊢
  have hmem : ∀ p : ℝ × ℝ, logDoubleWellPotential p.1 ≤ p.2 → p.1 ∈ Icc (-1 : ℝ) 1 := by
    intro p hp; by_contra hnot
    rw [logDoubleWellPotential_of_notMem_Icc hnot] at hp
    exact not_le_of_gt (EReal.coe_lt_top p.2) hp
  have h1 := hmem p₁ hp₁
  have h2 := hmem p₂ hp₂
  have hcomb : a * p₁.1 + b * p₂.1 ∈ Icc (-1 : ℝ) 1 := convex_Icc (-1 : ℝ) 1 h1 h2 ha hb hab
  rw [logDoubleWellPotential_of_mem_Icc h1, EReal.coe_le_coe_iff] at hp₁
  rw [logDoubleWellPotential_of_mem_Icc h2, EReal.coe_le_coe_iff] at hp₂
  rw [logDoubleWellPotential_of_mem_Icc hcomb, EReal.coe_le_coe_iff]
  have hp_pos : 1 + (a * p₁.1 + b * p₂.1) = a * (1 + p₁.1) + b * (1 + p₂.1) := by
    calc 1 + (a * p₁.1 + b * p₂.1) = (a + b) * 1 + (a * p₁.1 + b * p₂.1) := by rw [hab, one_mul]
      _ = a * (1 + p₁.1) + b * (1 + p₂.1) := by ring
  have hm_pos : 1 - (a * p₁.1 + b * p₂.1) = a * (1 - p₁.1) + b * (1 - p₂.1) := by
    calc 1 - (a * p₁.1 + b * p₂.1) = (a + b) * 1 - (a * p₁.1 + b * p₂.1) := by rw [hab, one_mul]
      _ = a * (1 - p₁.1) + b * (1 - p₂.1) := by ring
  have hc1 := Real.convexOn_mul_log.2 (show (0 : ℝ) ≤ 1 + p₁.1 by linarith [h1.1])
    (show (0 : ℝ) ≤ 1 + p₂.1 by linarith [h2.1]) ha hb hab
  have hc2 := Real.convexOn_mul_log.2 (show (0 : ℝ) ≤ 1 - p₁.1 by linarith [h1.2])
    (show (0 : ℝ) ≤ 1 - p₂.1 by linarith [h2.2]) ha hb hab
  simp only [smul_eq_mul] at hc1 hc2
  rw [hp_pos, hm_pos]; nlinarith

/-- `0` lies in the interior of the effective domain of `logDoubleWellPotential`. -/
theorem zero_mem_interior_dom_logDoubleWellPotential :
    (0 : ℝ) ∈ interior {r : ℝ | logDoubleWellPotential r ≠ ⊤} := by
  have hdom : {r : ℝ | logDoubleWellPotential r ≠ ⊤} = Icc (-1 : ℝ) 1 := by
    ext r; simp only [mem_ofPred_eq]
    by_cases hr : r ∈ Icc (-1 : ℝ) 1
    · rw [logDoubleWellPotential_of_mem_Icc hr]; exact iff_of_true (EReal.coe_ne_top _) hr
    · rw [logDoubleWellPotential_of_notMem_Icc hr]; exact iff_of_false (not_not.2 rfl) hr
  rw [hdom, interior_Icc]; norm_num

/-- On the open interval `(-1, 1)`, the subdifferential of `logDoubleWellPotential` is the
singleton `{Real.log ((1 + r) / (1 - r))}`. -/
theorem subdifferential_logDoubleWellPotential {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    subdifferential (innerₗ ℝ) logDoubleWellPotential r = {Real.log ((1 + r) / (1 - r))} := by
  have hr1 : 0 < 1 + r := by linarith [hr.1]
  have hr2 : 0 < 1 - r := by linarith [hr.2]
  have hr_Icc : r ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hr
  ext ξ; rw [mem_singleton_iff]
  constructor
  · intro hξ
    set f : ℝ → ℝ := fun s ↦ (1 + s) * Real.log (1 + s) + (1 - s) * Real.log (1 - s)
    have hfin : ∀ᶠ s in 𝓝 r, logDoubleWellPotential s ≠ ⊤ :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) fun s hs ↦ by
        change logDoubleWellPotential s ≠ ⊤
        rw [logDoubleWellPotential_of_mem_Icc (Ioo_subset_Icc_self hs)]; exact EReal.coe_ne_top _
    have heq : ∀ᶠ s in 𝓝 r, (logDoubleWellPotential s).toReal = f s :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) fun s hs ↦ by
        change (logDoubleWellPotential s).toReal = f s
        rw [logDoubleWellPotential_of_mem_Icc (Ioo_subset_Icc_self hs), EReal.toReal_coe]
    have ha : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 r := (hasDerivAt_id r).const_add 1
    have hb : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) r := (hasDerivAt_id r).const_sub 1
    have hderiv : HasDerivAt f (Real.log ((1 + r) / (1 - r))) r := by
      refine ((ha.mul (ha.log hr1.ne')).add (hb.mul (hb.log hr2.ne'))).congr_deriv ?_
      rw [Real.log_div hr1.ne' hr2.ne']; field_simp; ring
    exact eq_of_hasDerivAt_of_mem_subdifferential hfin heq hderiv hξ
  · rintro rfl
    rw [mem_subdifferential_iff]
    refine ⟨isProper_logDoubleWellPotential.ne_bot r, by
        rw [logDoubleWellPotential_of_mem_Icc hr_Icc]; exact EReal.coe_ne_top _, fun y ↦ ?_⟩
    by_cases hy : y ∈ Icc (-1 : ℝ) 1
    · rw [logDoubleWellPotential_of_mem_Icc hr_Icc, logDoubleWellPotential_of_mem_Icc hy,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
      rw [Real.log_div hr1.ne' hr2.ne']
      have h1 := mul_log_sub_mul_log_le hr1 (show 0 ≤ 1 + y by linarith [hy.1])
      have h2 := mul_log_sub_mul_log_le hr2 (show 0 ≤ 1 - y by linarith [hy.2])
      linarith
    · rw [logDoubleWellPotential_of_notMem_Icc hy]; exact le_top

/-- **Sharpness of the lower-bound hypothesis in interior coercivity.** The affine functional
`φ(r) = (-r : EReal)` is proper, lower semicontinuous, has convex real epigraph, and satisfies
`0 ∈ interior {r : ℝ | φ r ≠ ⊤}`, yet fails both the subdifferential coercivity bound and the
Yosida coercivity bound at `τ = 1`. -/
theorem exists_interior_dom_not_coercive_without_lower_bound :
    ∃ φ : ℝ → EReal,
      IsProper φ ∧ Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2} ∧ LowerSemicontinuous φ ∧
      (0 : ℝ) ∈ interior {r : ℝ | φ r ≠ ⊤} ∧
      (¬ ∃ δ₀ > 0, ∃ c₁ ≥ 0, ∀ r ξ : ℝ, ξ ∈ subdifferential (innerₗ ℝ) φ r →
        δ₀ * |ξ| - c₁ ≤ ξ * (r - 0)) ∧
      (¬ ∃ δ₀ > 0, ∃ c₁ ≥ 0, ∀ r : ℝ,
        δ₀ * |yosidaApprox φ 1 r| - c₁ ≤ yosidaApprox φ 1 r * (r - 0)) := by
  let φ : ℝ → EReal := fun r ↦ ((-r : ℝ) : EReal)
  have hφ : IsProper φ := isProper_coe (fun r ↦ -r)
  have hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, φ, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    nlinarith
  have hlsc : LowerSemicontinuous φ :=
    (continuous_coe_real_ereal.comp continuous_neg).lowerSemicontinuous
  have hdom : (0 : ℝ) ∈ interior {r : ℝ | φ r ≠ ⊤} := by
    rw [show {r : ℝ | φ r ≠ ⊤} = univ by ext r; simp [φ], interior_univ]; exact mem_univ 0
  have hsub : ∀ r : ℝ, (-1 : ℝ) ∈ subdifferential (innerₗ ℝ) φ r := fun r ↦ by
    rw [mem_subdifferential_coe_iff]; intro y
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]; linarith
  have hyos : ∀ r : ℝ, yosidaApprox φ 1 r = -1 := fun r ↦ by
    have hp : r + 1 = proximalMap φ 1 r := by
      rw [eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc zero_lt_one,
        mem_moreauYosidaResolvent_iff_mem_subdifferential hφ hconv zero_lt_one]
      simpa using hsub (r + 1)
    rw [yosidaApprox_apply, ← hp]; simp
  refine ⟨φ, hφ, hconv, hlsc, hdom, ?_, ?_⟩
  · rintro ⟨δ₀, hδ₀, c₁, hc₁, hbound⟩
    have h := hbound (c₁ + 1) (-1) (hsub (c₁ + 1)); norm_num at h; linarith
  · rintro ⟨δ₀, hδ₀, c₁, hc₁, hbound⟩
    have h := hbound (c₁ + 1); rw [hyos (c₁ + 1)] at h; norm_num at h; linarith

private lemma scaled_quad_props {a : ℝ} (ha : 0 < a) :
    let ψ : ℝ → EReal := fun r ↦ ((a * r ^ 2 / 2 : ℝ) : EReal)
    IsProper ψ ∧ Convex ℝ {p : ℝ × ℝ | ψ p.1 ≤ p.2} ∧ LowerSemicontinuous ψ ∧
      (∀ r, 0 ≤ ψ r) ∧ ψ 0 = 0 ∧
      (∀ r, subdifferential (innerₗ ℝ) ψ r = {a * r}) ∧
      (∀ r, minimalSubgradient 0 ψ r = a * r) ∧
      (∀ r, yosidaApprox ψ 1 r = (a / (1 + a)) * r) := by
  intro ψ
  have hψ : IsProper ψ := isProper_coe (fun r ↦ a * r ^ 2 / 2)
  have hconv : Convex ℝ {p : ℝ × ℝ | ψ p.1 ≤ p.2} := by
    have h2 : ConvexOn ℝ univ (fun r : ℝ ↦ r ^ 2) := (show Even 2 by decide).convexOn_pow
    refine convex_epigraph_of_convexOn_coe (f := fun r ↦ a * r ^ 2 / 2)
      ((h2.smul (by positivity : (0 : ℝ) ≤ a / 2)).congr
        fun r _ ↦ by simp only [smul_eq_mul]; ring)
  have hlsc : LowerSemicontinuous ψ :=
    (continuous_coe_real_ereal.comp
      ((continuous_const.mul (continuous_pow 2)).div_const 2)).lowerSemicontinuous
  have hnn : ∀ r : ℝ, 0 ≤ ψ r := fun r ↦ by
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; positivity
  have hsub : ∀ r : ℝ, subdifferential (innerₗ ℝ) ψ r = {a * r} := fun r ↦ by
    ext ξ; rw [mem_singleton_iff]
    constructor
    · intro hξ
      have hd : HasDerivAt (fun s : ℝ ↦ a * s ^ 2 / 2) (a * r) r :=
        (((hasDerivAt_pow 2 r).const_mul a).div_const 2).congr_deriv (by ring)
      exact eq_of_hasDerivAt_of_mem_subdifferential
        (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
        (Eventually.of_forall fun _ ↦ EReal.toReal_coe _) hd hξ
    · rintro rfl; rw [mem_subdifferential_coe_iff]; intro y
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg (y - r)]
  have hmin : ∀ r : ℝ, minimalSubgradient 0 ψ r = a * r := fun r ↦ by
    have hne : (strongSubdifferential 0 ψ r).Nonempty := by
      rw [strongSubdifferential_zero, hsub]; exact singleton_nonempty _
    have hmem := minimalSubgradient_mem hne
    rwa [strongSubdifferential_zero, hsub, mem_singleton_iff] at hmem
  have hyos : ∀ r : ℝ, yosidaApprox ψ 1 r = (a / (1 + a)) * r := fun r ↦ by
    have hpos : (0 : ℝ) < 1 + a := by linarith
    have hp : (1 + a)⁻¹ * r = proximalMap ψ 1 r := by
      rw [eq_proximalMap_iff_mem_moreauYosidaResolvent hψ hconv hlsc zero_lt_one,
        mem_moreauYosidaResolvent_iff_mem_subdifferential hψ hconv zero_lt_one, hsub,
        mem_singleton_iff]
      simp only [NNReal.coe_one, inv_one, one_smul]; field_simp; ring
    rw [yosidaApprox_apply, ← hp]
    simp only [NNReal.coe_one, inv_one, one_smul]; field_simp; ring
  exact ⟨hψ, hconv, hlsc, hnn, by simp [ψ], hsub, hmin, hyos⟩

/-- **Sharpness of `1 ≤ ϱ` in the Yosida domination transfer.** For every `ϱ ∈ (0, 1)`, there
exist proper, lower semicontinuous, convex-epigraph potentials `φ, ψ : ℝ → EReal` with `0 ≤ φ, ψ`,
`φ 0 = ψ 0 = 0`, identical nonempty subdifferential domains everywhere, and
`|∂°φ(r)| ≤ ϱ |∂°ψ(r)|` for all `r : ℝ`, yet `|yosidaApprox φ 1 1| > ϱ * |yosidaApprox ψ 1 1|`. -/
theorem exists_yosida_domination_failure_of_lt_one {ϱ : ℝ} (hϱ : ϱ ∈ Ioo (0 : ℝ) 1) :
    ∃ φ ψ : ℝ → EReal,
      IsProper φ ∧ Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2} ∧ LowerSemicontinuous φ ∧
      (∀ r, 0 ≤ φ r) ∧ φ 0 = 0 ∧
      IsProper ψ ∧ Convex ℝ {p : ℝ × ℝ | ψ p.1 ≤ p.2} ∧ LowerSemicontinuous ψ ∧
      (∀ r, 0 ≤ ψ r) ∧ ψ 0 = 0 ∧
      (∀ r, (subdifferential (innerₗ ℝ) ψ r).Nonempty →
        (subdifferential (innerₗ ℝ) φ r).Nonempty) ∧
      (∀ r, |minimalSubgradient 0 φ r| ≤ ϱ * |minimalSubgradient 0 ψ r|) ∧
      ¬ (|yosidaApprox φ 1 1| ≤ ϱ * |yosidaApprox ψ 1 1|) := by
  have hϱ_pos : 0 < ϱ := hϱ.1
  have hϱ_lt : ϱ < 1 := hϱ.2
  have ha : 0 < ϱ⁻¹ := inv_pos.2 hϱ_pos
  obtain ⟨hφ, hconvφ, hlscφ, hφ_nn, hφ_zero, hφ_sub, hφ_min, hφ_yos⟩ :=
    scaled_quad_props (a := 1) zero_lt_one
  obtain ⟨hψ, hconvψ, hlscψ, hψ_nn, hψ_zero, _, hψ_min, hψ_yos⟩ :=
    scaled_quad_props (a := ϱ⁻¹) ha
  refine ⟨fun r ↦ ((1 * r ^ 2 / 2 : ℝ) : EReal), fun r ↦ ((ϱ⁻¹ * r ^ 2 / 2 : ℝ) : EReal),
    hφ, hconvφ, hlscφ, hφ_nn, hφ_zero, hψ, hconvψ, hlscψ, hψ_nn, hψ_zero,
    fun r _ ↦ by rw [hφ_sub]; exact singleton_nonempty _, ?_, ?_⟩
  · intro r
    rw [hφ_min, hψ_min, one_mul, abs_mul, abs_of_pos ha, ← mul_assoc, mul_inv_cancel₀ hϱ_pos.ne',
      one_mul]
  · rw [hφ_yos, hψ_yos]
    have h1 : (1 : ℝ) / (1 + 1) * 1 = 1 / 2 := by norm_num
    have h2 : ϱ⁻¹ / (1 + ϱ⁻¹) * 1 = 1 / (ϱ + 1) := by field_simp
    rw [h1, h2, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (ϱ + 1))]
    push Not
    rw [show ϱ * (1 / (ϱ + 1)) = ϱ / (ϱ + 1) by ring,
      div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith

end ConcretePotentials

end TauCeti

end

end
