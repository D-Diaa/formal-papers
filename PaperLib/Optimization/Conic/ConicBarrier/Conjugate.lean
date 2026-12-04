module

public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Logarithmically Homogeneous Barriers, Euler Identities, and Conic Conjugate Duality

This module develops the multivariate calculus and Hilbert-space duality theory of
$\nu$-logarithmically homogeneous self-concordant barriers (`PaperLib.Conic.IsLHSCB`) and
Nesterov's conic conjugate barrier (`PaperLib.Conic.conjBarrier`):

1. **Logarithmic homogeneity, standard self-concordance, and $\nu$-LHSCBs**:
   `PaperLib.Conic.IsLogHomogeneousOn`, `PaperLib.Conic.IsSelfConcordantOn`, and
   `PaperLib.Conic.IsLHSCB` on proper cones, with basic domain-scaling, monotonicity, and
   sum-closure properties.
2. **First- and second-order Euler homogeneity identities**:
   `PaperLib.Conic.IsLogHomogeneousOn.fderiv_self_eq_neg`,
   `PaperLib.Conic.IsLogHomogeneousOn.inner_neg_gradient_eq`,
   `PaperLib.Conic.IsLogHomogeneousOn.gradient_smul`,
   `PaperLib.Conic.IsLogHomogeneousOn.fderiv_gradient_self`, and
   `PaperLib.Conic.IsLogHomogeneousOn.inner_fderiv_gradient_self`.
3. **Conic conjugate barriers, interior attainment, and gradient reciprocity**:
   `PaperLib.Conic.conjBarrier` and its `EReal` lift `PaperLib.Conic.conjBarrierEReal`, unique
   strict interior maximization from stationarity `-gradient f w₀ = r`
   (`PaperLib.Conic.strict_lt_of_neg_gradient_eq`,
   `PaperLib.Conic.conjBarrier_eq_of_neg_gradient_eq`,
   `PaperLib.Conic.conjBarrier_eq_neg_sub_of_isLogHomogeneousOn`), injectivity of `-gradient f` on
   `interior K` (`PaperLib.Conic.injOn_neg_gradient_of_strictConvexOn`), Fréchet differentiability
   of `conjBarrier` from continuous candidate conjugate gradients without second-order assumptions
   (`PaperLib.Conic.hasGradientAt_conjBarrier_of_continuousAt`,
   `PaperLib.Conic.gradient_conjBarrier_eq_of_continuousOn`), negative-gradient inversion, and
   logarithmic homogeneity of `conjBarrier` (`PaperLib.Conic.isLogHomogeneousOn_conjBarrier`).
4. **Second-order inverse-Hessian operator duality**:
   strict Fréchet differentiability of candidate conjugate gradients and of
   `gradient (conjBarrier K f)` via the Banach-space inverse function theorem
   (`PaperLib.Conic.hasStrictFDerivAt_gStar_symm`,
   `PaperLib.Conic.hasStrictFDerivAt_gradient_conjBarrier_symm`,
   `PaperLib.Conic.fderiv_gradient_conjBarrier_eq_symm`), directional-derivative evaluation
   (`PaperLib.Conic.hasDerivAt_gStar_line_symm`), and finite-dimensional right-inverse and
   positive-definite Hessian equivalence constructors
   (`PaperLib.Conic.continuousLinearEquivOfRightInverse`,
   `PaperLib.Conic.fderiv_gradient_conjBarrier_eq_of_rightInverse`,
   `PaperLib.Conic.continuousLinearEquivOfInnerPos`).
5. **Nonnegative orthant logarithmic barrier**:
   `PaperLib.Conic.orthantLogBarrier` on `ProperCone.nonnegOrthant (Fin d)`, proving
   `PaperLib.Conic.IsLHSCB` for all `d ≥ 1` (`[NeZero d]`), sharpness at `d = 0`, and closed-form
   primal/conjugate gradients, conjugate barrier values, and inverse-Hessian `(w i)^2 * (x i)`
   action.

## Main definitions

- `PaperLib.Conic.IsLogHomogeneousOn`: $\nu$-logarithmic homogeneity on a subset `U`.
- `PaperLib.Conic.IsSelfConcordantOn`: standard self-concordance on `U`.
- `PaperLib.Conic.IsLHSCB`: $\nu$-logarithmically homogeneous self-concordant barrier for a proper
  cone `K`.
- `PaperLib.Conic.conjBarrier`, `PaperLib.Conic.conjBarrierEReal`: real and extended-real conic
  conjugate barriers.
- `PaperLib.Conic.continuousLinearEquivOfRightInverse`,
  `PaperLib.Conic.continuousLinearEquivOfInnerPos`: finite-dimensional continuous linear equivalence
  constructors for Hessian operators.
- `PaperLib.Conic.orthantLogBarrier`, `PaperLib.Conic.orthantDiagCLM`,
  `PaperLib.Conic.orthantHessianEquiv`: nonnegative orthant logarithmic barrier and diagonal
  Hessian equivalence.

## Main results

- `PaperLib.Conic.IsLogHomogeneousOn.fderiv_self_eq_neg`,
  `PaperLib.Conic.IsLogHomogeneousOn.inner_gradient_eq_neg`,
  `PaperLib.Conic.IsLogHomogeneousOn.inner_neg_gradient_eq`,
  `PaperLib.Conic.IsLogHomogeneousOn.fderiv_smul`,
  `PaperLib.Conic.IsLogHomogeneousOn.gradient_smul`,
  `PaperLib.Conic.IsLogHomogeneousOn.fderiv_gradient_self`,
  `PaperLib.Conic.IsLogHomogeneousOn.inner_fderiv_gradient_self`.
- `PaperLib.Conic.strict_lt_of_neg_gradient_eq`,
  `PaperLib.Conic.isMaxOn_of_neg_gradient_eq`,
  `PaperLib.Conic.unique_max_of_neg_gradient_eq`,
  `PaperLib.Conic.bddAbove_conjBarrier_image_of_neg_gradient_eq`,
  `PaperLib.Conic.conjBarrier_eq_of_neg_gradient_eq`,
  `PaperLib.Conic.conjBarrierEReal_eq_coe_of_neg_gradient_eq`,
  `PaperLib.Conic.conjBarrier_eq_neg_sub_of_isLogHomogeneousOn`,
  `PaperLib.Conic.injOn_neg_gradient_of_strictConvexOn`,
  `PaperLib.Conic.hasGradientAt_conjBarrier_of_continuousAt`,
  `PaperLib.Conic.gradient_conjBarrier_eq_of_continuousAt`,
  `PaperLib.Conic.gradient_conjBarrier_eq_of_continuousOn`,
  `PaperLib.Conic.neg_gradient_neg_gradient_conjBarrier`,
  `PaperLib.Conic.neg_gradient_conjBarrier_neg_gradient`,
  `PaperLib.Conic.isLogHomogeneousOn_conjBarrier`,
  `PaperLib.Conic.isLogHomogeneousOn_conjBarrier_of_gStar`.
- `PaperLib.Conic.hasStrictFDerivAt_gradient_of_contDiffAt`,
  `PaperLib.Conic.hasStrictFDerivAt_gStar_symm`,
  `PaperLib.Conic.hasDerivAt_gStar_line_symm`,
  `PaperLib.Conic.hasStrictFDerivAt_gradient_conjBarrier_symm`,
  `PaperLib.Conic.fderiv_gradient_conjBarrier_eq_symm`,
  `PaperLib.Conic.symm_eq_fderiv_gradient_conjBarrier_apply`,
  `PaperLib.Conic.leftInverse_and_fderiv_gradient_conjBarrier_eq_of_rightInverse`,
  `PaperLib.Conic.fderiv_gradient_conjBarrier_eq_of_rightInverse`,
  `PaperLib.Conic.fderiv_gradient_conjBarrier_eq_of_contDiffAt_of_rightInverse`.
- `PaperLib.Conic.isLogHomogeneousOn_orthantLogBarrier`,
  `PaperLib.Conic.strictConvexOn_orthantLogBarrier`,
  `PaperLib.Conic.isSelfConcordantOn_orthantLogBarrier`,
  `PaperLib.Conic.isLHSCB_orthantLogBarrier`,
  `PaperLib.Conic.not_isLHSCB_orthantLogBarrier_zero`,
  `PaperLib.Conic.gradient_orthantLogBarrier_apply`,
  `PaperLib.Conic.inner_neg_gradient_orthantLogBarrier`,
  `PaperLib.Conic.conjBarrier_orthantLogBarrier`,
  `PaperLib.Conic.gradient_conjBarrier_orthantLogBarrier_apply`,
  `PaperLib.Conic.orthantHessianEquiv_symm_apply`,
  `PaperLib.Conic.fderiv_gradient_conjBarrier_orthantLogBarrier_apply`.

## References

- Y. Nesterov and A. Nemirovskii, *Interior-Point Polynomial Algorithms in Convex Programming*,
  SIAM, 1994. ISBN 978-0-89871-319-0, DOI `10.1137/1.9781611970791`.
- J. Renegar, *A Mathematical View of Interior-Point Methods in Convex Optimization*,
  SIAM, 2001. ISBN 978-0-89871-502-6, DOI `10.1137/1.9780898718812`.
- R. T. Rockafellar, *Conjugate Duality and Optimization*,
  SIAM, 1974. ISBN 978-0-89871-013-7, DOI `10.1137/1.9781611970524`.
- Yu. E. Nesterov and M. J. Todd, *Self-Scaled Barriers and Interior-Point Methods for Convex
  Programming*, Math. Oper. Res. 22 (1997), no. 1, 1–42. DOI `10.1287/moor.22.1.1`.
- Yu. E. Nesterov and M. J. Todd, *On the Riemannian Geometry Defined by Self-Concordant Barriers
  and Interior-Point Methods*, Found. Comput. Math. 2 (2002), no. 4, 333–361.
  DOI `10.1007/s102080010032`.
- O. Güler, *Barrier Functions in Interior Point Methods*, Math. Oper. Res. 21 (1996), no. 4,
  860–885. DOI `10.1287/moor.21.4.860`.
-/

public section

open Filter InnerProductSpace Set
open scoped Topology

namespace PaperLib.Conic

/-! ### 1. Logarithmic homogeneity, standard self-concordance, and $\nu$-LHSCBs -/

section LogHomogeneousDefs
variable {E : Type*} [SMul ℝ E]

/-- A function `f : E → ℝ` is `ν`-logarithmically homogeneous on `U ⊆ E` if `U` is closed under
strictly positive scalar multiplication and `f (θ • w) = f w - ν * Real.log θ` for every `w ∈ U`
and `θ > 0`. -/
@[expose] def IsLogHomogeneousOn (ν : ℝ) (f : E → ℝ) (U : Set E) : Prop :=
  ∀ ⦃w : E⦄, w ∈ U → ∀ ⦃θ : ℝ⦄, 0 < θ → θ • w ∈ U ∧ f (θ • w) = f w - ν * Real.log θ

/-- Definitional equality for `PaperLib.Conic.IsLogHomogeneousOn`. -/
lemma isLogHomogeneousOn_def (ν : ℝ) (f : E → ℝ) (U : Set E) :
    IsLogHomogeneousOn ν f U =
      (∀ ⦃w : E⦄, w ∈ U → ∀ ⦃θ : ℝ⦄, 0 < θ → θ • w ∈ U ∧ f (θ • w) = f w - ν * Real.log θ) :=
  rfl

/-- Characterization of `PaperLib.Conic.IsLogHomogeneousOn`. -/
@[grind =]
lemma isLogHomogeneousOn_iff {ν : ℝ} {f : E → ℝ} {U : Set E} :
    IsLogHomogeneousOn ν f U ↔
      ∀ ⦃w : E⦄, w ∈ U → ∀ ⦃θ : ℝ⦄, 0 < θ → θ • w ∈ U ∧ f (θ • w) = f w - ν * Real.log θ :=
  .rfl

/-- Positive scalar multiples remain in `U` under `PaperLib.Conic.IsLogHomogeneousOn`. -/
theorem IsLogHomogeneousOn.smul_mem {ν : ℝ} {f : E → ℝ} {U : Set E}
    (hf : IsLogHomogeneousOn ν f U) {w : E} (hw : w ∈ U) {θ : ℝ} (hθ : 0 < θ) :
    θ • w ∈ U :=
  (hf hw hθ).1

/-- Logarithmic scaling law `f (θ • w) = f w - ν * Real.log θ` under
`PaperLib.Conic.IsLogHomogeneousOn`. -/
theorem IsLogHomogeneousOn.apply_smul {ν : ℝ} {f : E → ℝ} {U : Set E}
    (hf : IsLogHomogeneousOn ν f U) {w : E} (hw : w ∈ U) {θ : ℝ} (hθ : 0 < θ) :
    f (θ • w) = f w - ν * Real.log θ :=
  (hf hw hθ).2

/-- Sum of `ν₁`- and `ν₂`-logarithmically homogeneous functions on `U` is
`(ν₁ + ν₂)`-logarithmically homogeneous on `U`. -/
theorem IsLogHomogeneousOn.add {ν₁ ν₂ : ℝ} {f₁ f₂ : E → ℝ} {U : Set E}
    (hf₁ : IsLogHomogeneousOn ν₁ f₁ U) (hf₂ : IsLogHomogeneousOn ν₂ f₂ U) :
    IsLogHomogeneousOn (ν₁ + ν₂) (fun w ↦ f₁ w + f₂ w) U :=
  fun _ hw _ hθ ↦ ⟨(hf₁ hw hθ).1, by dsimp only; rw [(hf₁ hw hθ).2, (hf₂ hw hθ).2]; ring⟩

end LogHomogeneousDefs

section SelfConcordantAndLHSCB
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `f : E → ℝ` is standard self-concordant on `U ⊆ E` if `f` is convex on `U`, `C^3`
on `U`, and satisfies `|D^3 f(w)[h, h, h]| ≤ 2 * (D^2 f(w)[h, h]) ^ (3 / 2)` for all `w ∈ U` and
`h : E`. -/
@[expose] def IsSelfConcordantOn (f : E → ℝ) (U : Set E) : Prop :=
  ConvexOn ℝ U f ∧ ContDiffOn ℝ 3 f U ∧
    ∀ ⦃w : E⦄, w ∈ U → ∀ h : E,
      |iteratedFDeriv ℝ 3 f w (fun _ ↦ h)| ≤ 2 * (iteratedFDeriv ℝ 2 f w ![h, h]) ^ ((3 : ℝ) / 2)

/-- Definitional equality for `PaperLib.Conic.IsSelfConcordantOn`. -/
lemma isSelfConcordantOn_def (f : E → ℝ) (U : Set E) :
    IsSelfConcordantOn f U =
      (ConvexOn ℝ U f ∧ ContDiffOn ℝ 3 f U ∧
        ∀ ⦃w : E⦄, w ∈ U → ∀ h : E,
          |iteratedFDeriv ℝ 3 f w (fun _ ↦ h)| ≤
            2 * (iteratedFDeriv ℝ 2 f w ![h, h]) ^ ((3 : ℝ) / 2)) :=
  rfl

/-- Characterization of `PaperLib.Conic.IsSelfConcordantOn`. -/
@[grind =]
lemma isSelfConcordantOn_iff {f : E → ℝ} {U : Set E} :
    IsSelfConcordantOn f U ↔
      ConvexOn ℝ U f ∧ ContDiffOn ℝ 3 f U ∧
        ∀ ⦃w : E⦄, w ∈ U → ∀ h : E,
          |iteratedFDeriv ℝ 3 f w (fun _ ↦ h)| ≤
            2 * (iteratedFDeriv ℝ 2 f w ![h, h]) ^ ((3 : ℝ) / 2) :=
  .rfl

/-- Convexity extracted from `PaperLib.Conic.IsSelfConcordantOn`. -/
theorem IsSelfConcordantOn.convexOn {f : E → ℝ} {U : Set E} (hf : IsSelfConcordantOn f U) :
    ConvexOn ℝ U f :=
  hf.1

/-- `C^3` smoothness extracted from `PaperLib.Conic.IsSelfConcordantOn`. -/
theorem IsSelfConcordantOn.contDiffOn {f : E → ℝ} {U : Set E} (hf : IsSelfConcordantOn f U) :
    ContDiffOn ℝ 3 f U :=
  hf.2.1

/-- Third-derivative cubic bound extracted from `PaperLib.Conic.IsSelfConcordantOn`. -/
theorem IsSelfConcordantOn.abs_iteratedFDeriv_three_le {f : E → ℝ} {U : Set E}
    (hf : IsSelfConcordantOn f U) {w : E} (hw : w ∈ U) (h : E) :
    |iteratedFDeriv ℝ 3 f w (fun _ ↦ h)| ≤ 2 * (iteratedFDeriv ℝ 2 f w ![h, h]) ^ ((3 : ℝ) / 2) :=
  hf.2.2 hw h

/-- Restriction of `PaperLib.Conic.IsSelfConcordantOn` to a convex subset `V ⊆ U`. -/
theorem IsSelfConcordantOn.mono {f : E → ℝ} {U V : Set E} (hf : IsSelfConcordantOn f U)
    (hVU : V ⊆ U) (hV : Convex ℝ V) : IsSelfConcordantOn f V :=
  ⟨hf.1.subset hVU hV, hf.2.1.mono hVU, fun _ hw h ↦ hf.2.2 (hVU hw) h⟩

/-- A function `f : E → ℝ` is a `ν`-logarithmically homogeneous self-concordant barrier (`ν`-LHSCB)
for a proper cone `K` if `1 ≤ ν`, `f` is standard self-concordant on `interior K`, `f` is
`ν`-logarithmically homogeneous on `interior K`, and `f(w) → +∞` as `w ∈ interior K` approaches
any boundary point `x ∈ frontier K`. -/
@[expose] def IsLHSCB (ν : ℝ) (K : ProperCone ℝ E) (f : E → ℝ) : Prop :=
  1 ≤ ν ∧ IsSelfConcordantOn f (interior (K : Set E)) ∧
    IsLogHomogeneousOn ν f (interior (K : Set E)) ∧
    ∀ x ∈ frontier (K : Set E), Filter.Tendsto f (nhdsWithin x (interior (K : Set E))) Filter.atTop

/-- Definitional equality for `PaperLib.Conic.IsLHSCB`. -/
lemma isLHSCB_def (ν : ℝ) (K : ProperCone ℝ E) (f : E → ℝ) :
    IsLHSCB ν K f =
      (1 ≤ ν ∧ IsSelfConcordantOn f (interior (K : Set E)) ∧
        IsLogHomogeneousOn ν f (interior (K : Set E)) ∧
        ∀ x ∈ frontier (K : Set E),
          Filter.Tendsto f (nhdsWithin x (interior (K : Set E))) Filter.atTop) :=
  rfl

/-- Characterization of `PaperLib.Conic.IsLHSCB`. -/
@[grind =]
lemma isLHSCB_iff {ν : ℝ} {K : ProperCone ℝ E} {f : E → ℝ} :
    IsLHSCB ν K f ↔
      1 ≤ ν ∧ IsSelfConcordantOn f (interior (K : Set E)) ∧
        IsLogHomogeneousOn ν f (interior (K : Set E)) ∧
        ∀ x ∈ frontier (K : Set E),
          Filter.Tendsto f (nhdsWithin x (interior (K : Set E))) Filter.atTop :=
  .rfl

/-- Barrier parameter lower bound `1 ≤ ν` for a `ν`-LHSCB. -/
theorem IsLHSCB.one_le {ν : ℝ} {K : ProperCone ℝ E} {f : E → ℝ} (hf : IsLHSCB ν K f) : 1 ≤ ν :=
  hf.1

/-- Standard self-concordance on `interior K` for a `ν`-LHSCB. -/
theorem IsLHSCB.isSelfConcordantOn {ν : ℝ} {K : ProperCone ℝ E} {f : E → ℝ} (hf : IsLHSCB ν K f) :
    IsSelfConcordantOn f (interior (K : Set E)) :=
  hf.2.1

/-- `ν`-logarithmic homogeneity on `interior K` for a `ν`-LHSCB. -/
theorem IsLHSCB.isLogHomogeneousOn {ν : ℝ} {K : ProperCone ℝ E} {f : E → ℝ} (hf : IsLHSCB ν K f) :
    IsLogHomogeneousOn ν f (interior (K : Set E)) :=
  hf.2.2.1

/-- Boundary blow-up of a `ν`-LHSCB along `interior K` at every `x ∈ frontier K`. -/
theorem IsLHSCB.tendsto_frontier_atTop {ν : ℝ} {K : ProperCone ℝ E} {f : E → ℝ}
    (hf : IsLHSCB ν K f) {x : E} (hx : x ∈ frontier (K : Set E)) :
    Filter.Tendsto f (nhdsWithin x (interior (K : Set E))) Filter.atTop :=
  hf.2.2.2 x hx

end SelfConcordantAndLHSCB

/-! ### 2. First- and second-order Euler homogeneity identities -/

section EulerFDeriv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order Fréchet Euler identity: if `f` is `ν`-logarithmically homogeneous on `U` and
Fréchet differentiable at `w ∈ U`, then `Df(w)[w] = -ν`. -/
theorem IsLogHomogeneousOn.fderiv_self_eq_neg {ν : ℝ} {f : E → ℝ} {U : Set E}
    (hf : IsLogHomogeneousOn ν f U) {w : E} (hw : w ∈ U) (hf_diff : DifferentiableAt ℝ f w) :
    fderiv ℝ f w w = -ν := by
  have hscale : HasDerivAt (fun θ : ℝ ↦ θ • w) w 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const w
  have hlhs : HasDerivAt (fun θ : ℝ ↦ f (θ • w)) (fderiv ℝ f w w) 1 := by
    have h1 : HasFDerivAt f (fderiv ℝ f w) ((1 : ℝ) • w) := by simpa using hf_diff.hasFDerivAt
    exact h1.comp_hasDerivAt 1 hscale
  have hev : (fun θ : ℝ ↦ f (θ • w)) =ᶠ[𝓝 (1 : ℝ)] fun θ ↦ f w - ν * Real.log θ := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with θ hθ
    exact hf.apply_smul hw hθ
  have hrhs : HasDerivAt (fun θ : ℝ ↦ f w - ν * Real.log θ) (-ν) 1 := by
    have hlog : HasDerivAt (fun θ : ℝ ↦ ν * Real.log θ) (ν * (1 : ℝ)⁻¹) 1 :=
      (Real.hasDerivAt_log one_ne_zero).const_mul ν
    simpa using (hasDerivAt_const (1 : ℝ) (f w)).fun_sub hlog
  exact hlhs.unique (hrhs.congr_of_eventuallyEq hev)

/-- Homogeneity of order `-1` for the Fréchet derivative of a `ν`-logarithmically homogeneous
function on an open set `U`: `Df(θ • w) = θ⁻¹ • Df(w)` for `w ∈ U` and `θ > 0`. -/
theorem IsLogHomogeneousOn.fderiv_smul {ν : ℝ} {f : E → ℝ} {U : Set E}
    (hf : IsLogHomogeneousOn ν f U) (hU : IsOpen U) (hf_diff : DifferentiableOn ℝ f U)
    {w : E} (hw : w ∈ U) {θ : ℝ} (hθ : 0 < θ) :
    fderiv ℝ f (θ • w) = θ⁻¹ • fderiv ℝ f w := by
  have hθw : θ • w ∈ U := hf.smul_mem hw hθ
  have hdw : DifferentiableAt ℝ f w := hf_diff.differentiableAt (hU.mem_nhds hw)
  have hdθw : DifferentiableAt ℝ f (θ • w) := hf_diff.differentiableAt (hU.mem_nhds hθw)
  have hev : (fun z : E ↦ f (θ • z)) =ᶠ[𝓝 w] fun z ↦ f z - ν * Real.log θ := by
    filter_upwards [hU.mem_nhds hw] with z hz
    exact hf.apply_smul hz hθ
  have hlhs : HasFDerivAt (fun z : E ↦ f (θ • z)) (θ • fderiv ℝ f (θ • w)) w := by
    have hsmul : HasFDerivAt (fun z : E ↦ θ • z) (θ • ContinuousLinearMap.id ℝ E) w :=
      (hasFDerivAt_id w).const_smul θ
    exact (hdθw.hasFDerivAt.comp w hsmul).congr_fderiv (by ext v; simp)
  have hrhs : HasFDerivAt (fun z : E ↦ f z - ν * Real.log θ) (fderiv ℝ f w) w :=
    hdw.hasFDerivAt.sub_const (ν * Real.log θ)
  have heq : θ • fderiv ℝ f (θ • w) = fderiv ℝ f w :=
    hlhs.unique (hrhs.congr_of_eventuallyEq hev)
  rw [← heq, inv_smul_smul₀ hθ.ne']

end EulerFDeriv

section EulerGradient
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- First-order Hilbert-gradient Euler identity: `⟪gradient f w, w⟫_ℝ = -ν` for `w ∈ U`. -/
theorem IsLogHomogeneousOn.inner_gradient_eq_neg {ν : ℝ} {f : E → ℝ} {U : Set E}
    (hf : IsLogHomogeneousOn ν f U) {w : E} (hw : w ∈ U) (hf_diff : DifferentiableAt ℝ f w) :
    ⟪gradient f w, w⟫_ℝ = -ν := by
  rw [inner_gradient_left]
  exact hf.fderiv_self_eq_neg hw hf_diff

/-- First-order negative-gradient Euler identity: `⟪-gradient f w, w⟫_ℝ = ν` for `w ∈ U`. -/
theorem IsLogHomogeneousOn.inner_neg_gradient_eq {ν : ℝ} {f : E → ℝ} {U : Set E}
    (hf : IsLogHomogeneousOn ν f U) {w : E} (hw : w ∈ U) (hf_diff : DifferentiableAt ℝ f w) :
    ⟪-gradient f w, w⟫_ℝ = ν := by
  rw [inner_neg_left, hf.inner_gradient_eq_neg hw hf_diff, neg_neg]

/-- Negative-degree homogeneity of the Hilbert-space gradient on an open set `U`:
`gradient f (θ • w) = θ⁻¹ • gradient f w` for `w ∈ U` and `θ > 0`. -/
theorem IsLogHomogeneousOn.gradient_smul {ν : ℝ} {f : E → ℝ} {U : Set E}
    (hf : IsLogHomogeneousOn ν f U) (hU : IsOpen U) (hf_diff : DifferentiableOn ℝ f U)
    {w : E} (hw : w ∈ U) {θ : ℝ} (hθ : 0 < θ) :
    gradient f (θ • w) = θ⁻¹ • gradient f w := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, map_smul, toDual_gradient, hf.fderiv_smul hU hf_diff hw hθ]

/-- Second-order Euler identity for the Hessian operator `D(gradient f)(w)`: if `f` is `C^2` and
`ν`-logarithmically homogeneous on an open set `U`, then `D(gradient f)(w)[w] = -gradient f w`
for every `w ∈ U`. -/
theorem IsLogHomogeneousOn.fderiv_gradient_self {ν : ℝ} {f : E → ℝ} {U : Set E}
    (hf : IsLogHomogeneousOn ν f U) (hU : IsOpen U) (hf_c2 : ContDiffOn ℝ 2 f U)
    {w : E} (hw : w ∈ U) :
    fderiv ℝ (gradient f) w w = -gradient f w := by
  have hf_diff : DifferentiableOn ℝ f U := hf_c2.differentiableOn (by norm_num)
  have hgrad_diff : DifferentiableAt ℝ (gradient f) w :=
    ((hf_c2.contDiffAt (hU.mem_nhds hw)).gradient_right (m := 1) le_rfl).differentiableAt
      one_ne_zero
  have hscale : HasDerivAt (fun θ : ℝ ↦ θ • w) w 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const w
  have hlhs : HasDerivAt (fun θ : ℝ ↦ gradient f (θ • w)) (fderiv ℝ (gradient f) w w) 1 := by
    have h1 : HasFDerivAt (gradient f) (fderiv ℝ (gradient f) w) ((1 : ℝ) • w) := by
      simpa using hgrad_diff.hasFDerivAt
    exact h1.comp_hasDerivAt 1 hscale
  have hev : (fun θ : ℝ ↦ gradient f (θ • w)) =ᶠ[𝓝 (1 : ℝ)] fun θ ↦ θ⁻¹ • gradient f w := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with θ hθ
    exact hf.gradient_smul hU hf_diff hw hθ
  have hrhs : HasDerivAt (fun θ : ℝ ↦ θ⁻¹ • gradient f w) (-gradient f w) 1 := by
    simpa using (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).smul_const (gradient f w)
  exact hlhs.unique (hrhs.congr_of_eventuallyEq hev)

/-- Quadratic Euler identity for the Hessian operator: `⟪D(gradient f)(w)[w], w⟫_ℝ = ν` for `C^2`
`ν`-logarithmically homogeneous `f` on an open set `U`. -/
theorem IsLogHomogeneousOn.inner_fderiv_gradient_self {ν : ℝ} {f : E → ℝ} {U : Set E}
    (hf : IsLogHomogeneousOn ν f U) (hU : IsOpen U) (hf_c2 : ContDiffOn ℝ 2 f U)
    {w : E} (hw : w ∈ U) :
    ⟪fderiv ℝ (gradient f) w w, w⟫_ℝ = ν := by
  rw [hf.fderiv_gradient_self hU hf_c2 hw]
  exact hf.inner_neg_gradient_eq hw
    ((hf_c2.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hw))

end EulerGradient

/-! ### 3. Conic conjugate barriers, interior attainment, and gradient reciprocity -/

section ConjBarrierDefs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Nesterov's real-valued conic conjugate barrier
`f^*(r) = sSup { -⟪r, w⟫_ℝ - f w | w ∈ interior K }`. -/
@[expose] noncomputable def conjBarrier (K : ProperCone ℝ E) (f : E → ℝ) (r : E) : ℝ :=
  sSup ((fun w : E ↦ -⟪r, w⟫_ℝ - f w) '' interior (K : Set E))

/-- Definitional equality for `PaperLib.Conic.conjBarrier`. -/
lemma conjBarrier_def (K : ProperCone ℝ E) (f : E → ℝ) (r : E) :
    conjBarrier K f r = sSup ((fun w : E ↦ -⟪r, w⟫_ℝ - f w) '' interior (K : Set E)) :=
  rfl

/-- Extended-real conic conjugate barrier
`f^*_EReal(r) = sSup { ((-⟪r, w⟫_ℝ - f w : ℝ) : EReal) | w ∈ interior K }`. -/
@[expose] noncomputable def conjBarrierEReal (K : ProperCone ℝ E) (f : E → ℝ) (r : E) : EReal :=
  sSup ((fun w : E ↦ ((-⟪r, w⟫_ℝ - f w : ℝ) : EReal)) '' interior (K : Set E))

/-- Definitional equality for `PaperLib.Conic.conjBarrierEReal`. -/
lemma conjBarrierEReal_def (K : ProperCone ℝ E) (f : E → ℝ) (r : E) :
    conjBarrierEReal K f r =
      sSup ((fun w : E ↦ ((-⟪r, w⟫_ℝ - f w : ℝ) : EReal)) '' interior (K : Set E)) :=
  rfl

/-- Conic Fenchel--Young inequality in `ℝ` under boundedness above of the conjugate objective on
`interior K`. -/
theorem le_conjBarrier {K : ProperCone ℝ E} {f : E → ℝ} {r w : E}
    (hw : w ∈ interior (K : Set E))
    (hbdd : BddAbove ((fun z : E ↦ -⟪r, z⟫_ℝ - f z) '' interior (K : Set E))) :
    -⟪r, w⟫_ℝ - f w ≤ conjBarrier K f r :=
  le_csSup hbdd ⟨w, hw, rfl⟩

/-- Unconditional conic Fenchel--Young inequality in `EReal` for `w ∈ interior K`. -/
theorem coe_le_conjBarrierEReal {K : ProperCone ℝ E} {f : E → ℝ} {r w : E}
    (hw : w ∈ interior (K : Set E)) :
    ((-⟪r, w⟫_ℝ - f w : ℝ) : EReal) ≤ conjBarrierEReal K f r :=
  le_sSup ⟨w, hw, rfl⟩

/-- If `K` is solid, `f` is `ν`-logarithmically homogeneous on `interior K`, `V` is closed under
positive scaling, and the conjugate objective is bounded above on `interior K` for every `r ∈ V`,
then `conjBarrier K f` is `ν`-logarithmically homogeneous on `V`. -/
theorem isLogHomogeneousOn_conjBarrier {K : ProperCone ℝ E} (hK : K.IsSolid)
    {ν : ℝ} {f : E → ℝ} (hf_hom : IsLogHomogeneousOn ν f (interior (K : Set E)))
    {V : Set E} (hV_scale : ∀ ⦃r : E⦄, r ∈ V → ∀ ⦃θ : ℝ⦄, 0 < θ → θ • r ∈ V)
    (hbdd : ∀ r ∈ V, BddAbove ((fun w : E ↦ -⟪r, w⟫_ℝ - f w) '' interior (K : Set E))) :
    IsLogHomogeneousOn ν (conjBarrier K f) V := by
  intro r hr θ hθ
  refine ⟨hV_scale hr hθ, ?_⟩
  have hθinv : 0 < θ⁻¹ := inv_pos.mpr hθ
  have himg : ((fun w : E ↦ -⟪θ • r, w⟫_ℝ - f w) '' interior (K : Set E)) =
      (fun t : ℝ ↦ t + -(ν * Real.log θ)) ''
        ((fun u : E ↦ -⟪r, u⟫_ℝ - f u) '' interior (K : Set E)) := by
    ext y
    simp only [mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨-⟪r, θ • w⟫_ℝ - f (θ • w), ⟨θ • w, hf_hom.smul_mem hw hθ, rfl⟩, ?_⟩
      rw [hf_hom.apply_smul hw hθ, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨θ⁻¹ • u, hf_hom.smul_mem hu hθinv, ?_⟩
      rw [hf_hom.apply_smul hu hθinv, Real.log_inv, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, mul_inv_cancel_left₀ hθ.ne']
      ring
  obtain ⟨u₀, hu₀⟩ := hK
  have hne : ((fun u : E ↦ -⟪r, u⟫_ℝ - f u) '' interior (K : Set E)).Nonempty :=
    ⟨-⟪r, u₀⟫_ℝ - f u₀, u₀, hu₀, rfl⟩
  rw [conjBarrier_def, conjBarrier_def, himg]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt (hne.image _) ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    linarith [le_csSup (hbdd r hr) ht]
  · intro b hb
    obtain ⟨t, ht, hbt⟩ := exists_lt_of_lt_csSup hne (by linarith : b + ν * Real.log θ < sSup _)
    exact ⟨t + -(ν * Real.log θ), ⟨t, ht, rfl⟩, by linarith⟩

end ConjBarrierDefs

section ConjBarrierAttainment
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Strict first-order stationarity inequality on `interior K`: if `f` is strictly convex and
Fréchet differentiable on `interior K` and `-gradient f w₀ = r` at `w₀ ∈ interior K`, then every
`w ∈ interior K` with `w ≠ w₀` satisfies `-⟪r, w⟫_ℝ - f w < -⟪r, w₀⟫_ℝ - f w₀`. -/
theorem strict_lt_of_neg_gradient_eq {K : ProperCone ℝ E} {f : E → ℝ}
    (hf_conv : StrictConvexOn ℝ (interior (K : Set E)) f)
    (hf_diff : DifferentiableOn ℝ f (interior (K : Set E)))
    {w₀ r : E} (hw₀ : w₀ ∈ interior (K : Set E)) (hstat : -gradient f w₀ = r)
    {w : E} (hw : w ∈ interior (K : Set E)) (hne : w ≠ w₀) :
    -⟪r, w⟫_ℝ - f w < -⟪r, w₀⟫_ℝ - f w₀ := by
  let φ : ℝ → E := fun t ↦ w₀ + t • (w - w₀)
  have hφ0 : φ 0 = w₀ := by simp [φ]
  have hφ1 : φ 1 = w := by simp [φ]
  have hφ_mem : ∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ interior (K : Set E) := by
    intro t ht
    have hcombo : (1 - t) • w₀ + t • w = φ t := by
      dsimp [φ]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [← hcombo]
    exact hf_conv.1 hw₀ hw (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hsc : StrictConvexOn ℝ (Icc (0 : ℝ) 1) (f ∘ φ) := by
    refine ⟨convex_Icc 0 1, fun s hs t ht hst a b ha hb hab ↦ ?_⟩
    have hφ_ne : φ s ≠ φ t := fun heq ↦ hst <| by
      have hsub : (s - t) • (w - w₀) = 0 := by
        have h1 : w₀ + s • (w - w₀) = w₀ + t • (w - w₀) := heq
        rw [sub_smul]; exact sub_eq_zero.mpr (add_left_cancel h1)
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hne))
    have haff : φ (a * s + b * t) = a • φ s + b • φ t := by
      dsimp [φ]
      calc w₀ + (a * s + b * t) • (w - w₀)
          = (a + b) • w₀ + (a • (s • (w - w₀)) + b • (t • (w - w₀))) := by
            rw [hab, one_smul, add_smul, mul_smul, mul_smul]
        _ = a • (w₀ + s • (w - w₀)) + b • (w₀ + t • (w - w₀)) := by
            rw [add_smul, smul_add, smul_add]; abel
    simpa only [Function.comp_apply, smul_eq_mul, haff] using
      hf_conv.2 (hφ_mem s hs) (hφ_mem t ht) hφ_ne ha hb hab
  have hφ_deriv : HasDerivAt φ (w - w₀) 0 := by
    simpa [φ] using ((hasDerivAt_id (0 : ℝ)).smul_const (w - w₀)).const_add w₀
  have hf_w₀ : HasFDerivAt f (fderiv ℝ f w₀) (φ 0) := by
    rw [hφ0]
    exact (hf_diff.differentiableAt (isOpen_interior.mem_nhds hw₀)).hasFDerivAt
  have hcomp : HasDerivAt (f ∘ φ) (fderiv ℝ f w₀ (w - w₀)) 0 :=
    hf_w₀.comp_hasDerivAt 0 hφ_deriv
  have hlt := hsc.lt_slope_of_hasDerivAt (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one hcomp
  rw [slope_def_field, Function.comp_apply, Function.comp_apply, hφ1, hφ0, sub_zero, div_one,
    ← inner_gradient_left] at hlt
  have hgrad : gradient f w₀ = -r := by rw [← hstat, neg_neg]
  rw [hgrad, inner_neg_left, inner_sub_right] at hlt
  linarith

/-- Stationarity `-gradient f w₀ = r` at `w₀ ∈ interior K` implies `w₀` globally maximizes
`w ↦ -⟪r, w⟫_ℝ - f w` on `interior K`. -/
theorem isMaxOn_of_neg_gradient_eq {K : ProperCone ℝ E} {f : E → ℝ}
    (hf_conv : StrictConvexOn ℝ (interior (K : Set E)) f)
    (hf_diff : DifferentiableOn ℝ f (interior (K : Set E)))
    {w₀ r : E} (hw₀ : w₀ ∈ interior (K : Set E)) (hstat : -gradient f w₀ = r) :
    IsMaxOn (fun w : E ↦ -⟪r, w⟫_ℝ - f w) (interior (K : Set E)) w₀ := by
  intro w hw
  rcases eq_or_ne w w₀ with rfl | hne
  · exact le_rfl
  · exact (strict_lt_of_neg_gradient_eq hf_conv hf_diff hw₀ hstat hw hne).le

/-- Uniqueness of the interior maximizer of `w ↦ -⟪r, w⟫_ℝ - f w` when `-gradient f w₀ = r`. -/
theorem unique_max_of_neg_gradient_eq {K : ProperCone ℝ E} {f : E → ℝ}
    (hf_conv : StrictConvexOn ℝ (interior (K : Set E)) f)
    (hf_diff : DifferentiableOn ℝ f (interior (K : Set E)))
    {w₀ r : E} (hw₀ : w₀ ∈ interior (K : Set E)) (hstat : -gradient f w₀ = r)
    {w : E} (hw : w ∈ interior (K : Set E))
    (hmax : IsMaxOn (fun z : E ↦ -⟪r, z⟫_ℝ - f z) (interior (K : Set E)) w) :
    w = w₀ := by
  by_contra hne
  exact (strict_lt_of_neg_gradient_eq hf_conv hf_diff hw₀ hstat hw hne).not_ge (hmax hw₀)

/-- Boundedness above of the conjugate objective image on `interior K` whenever `-gradient f w₀ = r`
for some `w₀ ∈ interior K`. -/
theorem bddAbove_conjBarrier_image_of_neg_gradient_eq {K : ProperCone ℝ E} {f : E → ℝ}
    (hf_conv : StrictConvexOn ℝ (interior (K : Set E)) f)
    (hf_diff : DifferentiableOn ℝ f (interior (K : Set E)))
    {w₀ r : E} (hw₀ : w₀ ∈ interior (K : Set E)) (hstat : -gradient f w₀ = r) :
    BddAbove ((fun w : E ↦ -⟪r, w⟫_ℝ - f w) '' interior (K : Set E)) := by
  refine ⟨-⟪r, w₀⟫_ℝ - f w₀, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact isMaxOn_of_neg_gradient_eq hf_conv hf_diff hw₀ hstat hw

/-- Exact attainment formula `conjBarrier K f r = -⟪r, w₀⟫_ℝ - f w₀` when `-gradient f w₀ = r` at
`w₀ ∈ interior K`. -/
theorem conjBarrier_eq_of_neg_gradient_eq {K : ProperCone ℝ E} {f : E → ℝ}
    (hf_conv : StrictConvexOn ℝ (interior (K : Set E)) f)
    (hf_diff : DifferentiableOn ℝ f (interior (K : Set E)))
    {w₀ r : E} (hw₀ : w₀ ∈ interior (K : Set E)) (hstat : -gradient f w₀ = r) :
    conjBarrier K f r = -⟪r, w₀⟫_ℝ - f w₀ := by
  rw [conjBarrier_def]
  exact IsGreatest.csSup_eq ⟨⟨w₀, hw₀, rfl⟩, by
    rintro _ ⟨w, hw, rfl⟩
    exact isMaxOn_of_neg_gradient_eq hf_conv hf_diff hw₀ hstat hw⟩

/-- Extended-real attainment formula `conjBarrierEReal K f r = ↑(-⟪r, w₀⟫_ℝ - f w₀)` when
`-gradient f w₀ = r` at `w₀ ∈ interior K`. -/
theorem conjBarrierEReal_eq_coe_of_neg_gradient_eq {K : ProperCone ℝ E} {f : E → ℝ}
    (hf_conv : StrictConvexOn ℝ (interior (K : Set E)) f)
    (hf_diff : DifferentiableOn ℝ f (interior (K : Set E)))
    {w₀ r : E} (hw₀ : w₀ ∈ interior (K : Set E)) (hstat : -gradient f w₀ = r) :
    conjBarrierEReal K f r = ((-⟪r, w₀⟫_ℝ - f w₀ : ℝ) : EReal) := by
  refine le_antisymm (sSup_le ?_) (coe_le_conjBarrierEReal hw₀)
  rintro _ ⟨w, hw, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (isMaxOn_of_neg_gradient_eq hf_conv hf_diff hw₀ hstat hw)

/-- Euler simplified conjugate value `conjBarrier K f r = -ν - f w₀` when `f` is strictly convex,
Fréchet differentiable, and `ν`-logarithmically homogeneous on `interior K` with
`-gradient f w₀ = r`. -/
theorem conjBarrier_eq_neg_sub_of_isLogHomogeneousOn {K : ProperCone ℝ E} {f : E → ℝ}
    (hf_conv : StrictConvexOn ℝ (interior (K : Set E)) f)
    (hf_diff : DifferentiableOn ℝ f (interior (K : Set E)))
    {ν : ℝ} (hf_hom : IsLogHomogeneousOn ν f (interior (K : Set E)))
    {w₀ r : E} (hw₀ : w₀ ∈ interior (K : Set E)) (hstat : -gradient f w₀ = r) :
    conjBarrier K f r = -ν - f w₀ := by
  rw [conjBarrier_eq_of_neg_gradient_eq hf_conv hf_diff hw₀ hstat, ← hstat,
    hf_hom.inner_neg_gradient_eq hw₀ (hf_diff.differentiableAt (isOpen_interior.mem_nhds hw₀))]

/-- Strict convexity and differentiability of `f` on `interior K` imply injectivity of the negative
gradient `w ↦ -gradient f w` on `interior K`. -/
theorem injOn_neg_gradient_of_strictConvexOn {K : ProperCone ℝ E} {f : E → ℝ}
    (hf_conv : StrictConvexOn ℝ (interior (K : Set E)) f)
    (hf_diff : DifferentiableOn ℝ f (interior (K : Set E))) :
    Set.InjOn (fun w ↦ -gradient f w) (interior (K : Set E)) := by
  intro w₁ hw₁ w₂ hw₂ heq
  exact unique_max_of_neg_gradient_eq hf_conv hf_diff hw₂ heq.symm hw₁
    (isMaxOn_of_neg_gradient_eq hf_conv hf_diff hw₁ rfl)

/-- Candidate conjugate gradient theorem: if `V` is open, `-gStar r ∈ interior K` and
`-gradient f (-gStar r) = r` for all `r ∈ V`, and `gStar` is continuous at `r₀ ∈ V`, then
`conjBarrier K f` has Hilbert-space gradient `gStar r₀` at `r₀`. -/
theorem hasGradientAt_conjBarrier_of_continuousAt {K : ProperCone ℝ E} {f : E → ℝ}
    (hf_conv : StrictConvexOn ℝ (interior (K : Set E)) f)
    (hf_diff : DifferentiableOn ℝ f (interior (K : Set E)))
    {V : Set E} (hV : IsOpen V) {gStar : E → E}
    (hg : ∀ r ∈ V, -gStar r ∈ interior (K : Set E) ∧ -gradient f (-gStar r) = r)
    {r₀ : E} (hr₀ : r₀ ∈ V) (hg_cont : ContinuousAt gStar r₀) :
    HasGradientAt (conjBarrier K f) (gStar r₀) r₀ := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hnorm : ∀ᶠ r in 𝓝 r₀, ‖gStar r - gStar r₀‖ < c := by
    have h0 : ‖gStar r₀ - gStar r₀‖ = 0 := by simp
    have htend : Tendsto (fun r ↦ ‖gStar r - gStar r₀‖) (𝓝 r₀) (𝓝 0) := by
      rw [← h0]
      exact (hg_cont.sub continuousAt_const).norm.tendsto
    exact htend.eventually (Iio_mem_nhds hc)
  filter_upwards [hV.mem_nhds hr₀, hnorm] with r hr hrc
  obtain ⟨hw₀, hstat₀⟩ := hg r₀ hr₀
  obtain ⟨hw, hstat⟩ := hg r hr
  have hval₀ := conjBarrier_eq_of_neg_gradient_eq hf_conv hf_diff hw₀ hstat₀
  have hval := conjBarrier_eq_of_neg_gradient_eq hf_conv hf_diff hw hstat
  have hlow : -⟪r, -gStar r₀⟫_ℝ - f (-gStar r₀) ≤ conjBarrier K f r :=
    le_conjBarrier hw₀ (bddAbove_conjBarrier_image_of_neg_gradient_eq hf_conv hf_diff hw hstat)
  have hhigh : -⟪r₀, -gStar r⟫_ℝ - f (-gStar r) ≤ conjBarrier K f r₀ :=
    le_conjBarrier hw (bddAbove_conjBarrier_image_of_neg_gradient_eq hf_conv hf_diff hw₀ hstat₀)
  have hge0 : 0 ≤ conjBarrier K f r - conjBarrier K f r₀ - ⟪gStar r₀, r - r₀⟫_ℝ := by
    have h1 : -⟪r, -gStar r₀⟫_ℝ - f (-gStar r₀) =
        conjBarrier K f r₀ + ⟪gStar r₀, r - r₀⟫_ℝ := by
      rw [hval₀, inner_neg_right, inner_neg_right, inner_sub_right, real_inner_comm r (gStar r₀),
        real_inner_comm r₀ (gStar r₀)]
      ring
    linarith
  have hle_inner :
      conjBarrier K f r - conjBarrier K f r₀ - ⟪gStar r₀, r - r₀⟫_ℝ ≤
        ⟪gStar r - gStar r₀, r - r₀⟫_ℝ := by
    have h2 : -⟪r₀, -gStar r⟫_ℝ - f (-gStar r) =
        conjBarrier K f r - ⟪gStar r, r - r₀⟫_ℝ := by
      rw [hval, inner_neg_right, inner_neg_right, inner_sub_right, real_inner_comm r (gStar r),
        real_inner_comm r₀ (gStar r)]
      ring
    rw [inner_sub_left]
    linarith
  rw [Real.norm_of_nonneg hge0]
  calc conjBarrier K f r - conjBarrier K f r₀ - ⟪gStar r₀, r - r₀⟫_ℝ
      ≤ ⟪gStar r - gStar r₀, r - r₀⟫_ℝ := hle_inner
    _ ≤ ‖gStar r - gStar r₀‖ * ‖r - r₀‖ := real_inner_le_norm _ _
    _ ≤ c * ‖r - r₀‖ := mul_le_mul_of_nonneg_right hrc.le (norm_nonneg _)

/-- Pointwise gradient formula `gradient (conjBarrier K f) r₀ = gStar r₀` from continuity of
`gStar` at `r₀ ∈ V`. -/
theorem gradient_conjBarrier_eq_of_continuousAt {K : ProperCone ℝ E} {f : E → ℝ}
    (hf_conv : StrictConvexOn ℝ (interior (K : Set E)) f)
    (hf_diff : DifferentiableOn ℝ f (interior (K : Set E)))
    {V : Set E} (hV : IsOpen V) {gStar : E → E}
    (hg : ∀ r ∈ V, -gStar r ∈ interior (K : Set E) ∧ -gradient f (-gStar r) = r)
    {r₀ : E} (hr₀ : r₀ ∈ V) (hg_cont : ContinuousAt gStar r₀) :
    gradient (conjBarrier K f) r₀ = gStar r₀ :=
  (hasGradientAt_conjBarrier_of_continuousAt hf_conv hf_diff hV hg hr₀ hg_cont).gradient

/-- If `gStar` is continuous on the open set `V`, then `gradient (conjBarrier K f) r = gStar r`
for every `r ∈ V`. -/
theorem gradient_conjBarrier_eq_of_continuousOn {K : ProperCone ℝ E} {f : E → ℝ}
    (hf_conv : StrictConvexOn ℝ (interior (K : Set E)) f)
    (hf_diff : DifferentiableOn ℝ f (interior (K : Set E)))
    {V : Set E} (hV : IsOpen V) {gStar : E → E}
    (hg : ∀ r ∈ V, -gStar r ∈ interior (K : Set E) ∧ -gradient f (-gStar r) = r)
    (hg_cont : ContinuousOn gStar V) {r : E} (hr : r ∈ V) :
    gradient (conjBarrier K f) r = gStar r :=
  gradient_conjBarrier_eq_of_continuousAt hf_conv hf_diff hV hg hr
    (hg_cont.continuousAt (hV.mem_nhds hr))

/-- Dual-to-primal negative-gradient inversion: `-gradient f (-gradient (conjBarrier K f) r) = r`
for all `r ∈ V` when `gStar` is continuous on `V`. -/
theorem neg_gradient_neg_gradient_conjBarrier {K : ProperCone ℝ E} {f : E → ℝ}
    (hf_conv : StrictConvexOn ℝ (interior (K : Set E)) f)
    (hf_diff : DifferentiableOn ℝ f (interior (K : Set E)))
    {V : Set E} (hV : IsOpen V) {gStar : E → E}
    (hg : ∀ r ∈ V, -gStar r ∈ interior (K : Set E) ∧ -gradient f (-gStar r) = r)
    (hg_cont : ContinuousOn gStar V) {r : E} (hr : r ∈ V) :
    -gradient f (-gradient (conjBarrier K f) r) = r := by
  rw [gradient_conjBarrier_eq_of_continuousOn hf_conv hf_diff hV hg hg_cont hr]
  exact (hg r hr).2

/-- Primal-to-dual negative-gradient inversion: `-gradient (conjBarrier K f) (-gradient f w) = w`
for every `w ∈ interior K` with `-gradient f w ∈ V` when `gStar` is continuous on `V`. -/
theorem neg_gradient_conjBarrier_neg_gradient {K : ProperCone ℝ E} {f : E → ℝ}
    (hf_conv : StrictConvexOn ℝ (interior (K : Set E)) f)
    (hf_diff : DifferentiableOn ℝ f (interior (K : Set E)))
    {V : Set E} (hV : IsOpen V) {gStar : E → E}
    (hg : ∀ r ∈ V, -gStar r ∈ interior (K : Set E) ∧ -gradient f (-gStar r) = r)
    (hg_cont : ContinuousOn gStar V) {w : E} (hw : w ∈ interior (K : Set E))
    (hwV : -gradient f w ∈ V) :
    -gradient (conjBarrier K f) (-gradient f w) = w := by
  have hmem : -gradient (conjBarrier K f) (-gradient f w) ∈ interior (K : Set E) := by
    rw [gradient_conjBarrier_eq_of_continuousOn hf_conv hf_diff hV hg hg_cont hwV]
    exact (hg (-gradient f w) hwV).1
  exact injOn_neg_gradient_of_strictConvexOn hf_conv hf_diff hmem hw
    (neg_gradient_neg_gradient_conjBarrier hf_conv hf_diff hV hg hg_cont hwV)

/-- `ν`-logarithmic homogeneity of `conjBarrier K f` on a positively homogeneous set `V` admitting
an interior stationary witness map `gStar`. -/
theorem isLogHomogeneousOn_conjBarrier_of_gStar {K : ProperCone ℝ E} {f : E → ℝ}
    (hf_conv : StrictConvexOn ℝ (interior (K : Set E)) f)
    (hf_diff : DifferentiableOn ℝ f (interior (K : Set E)))
    {ν : ℝ} (hf_hom : IsLogHomogeneousOn ν f (interior (K : Set E)))
    {V : Set E} (hV_scale : ∀ ⦃r : E⦄, r ∈ V → ∀ ⦃θ : ℝ⦄, 0 < θ → θ • r ∈ V)
    {gStar : E → E}
    (hg : ∀ r ∈ V, -gStar r ∈ interior (K : Set E) ∧ -gradient f (-gStar r) = r) :
    IsLogHomogeneousOn ν (conjBarrier K f) V := by
  intro r hr θ hθ
  have hK : K.IsSolid := ⟨-gStar r, (hg r hr).1⟩
  exact isLogHomogeneousOn_conjBarrier hK hf_hom hV_scale
    (fun z hz ↦ bddAbove_conjBarrier_image_of_neg_gradient_eq hf_conv hf_diff (hg z hz).1
      (hg z hz).2)
    hr hθ

end ConjBarrierAttainment

/-! ### 4. Second-order inverse-Hessian operator duality -/

section InverseHessian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If `f` is `C^2` at `u`, then `gradient f` is strictly Fréchet differentiable at `u` with
derivative `fderiv ℝ (gradient f) u`. -/
theorem hasStrictFDerivAt_gradient_of_contDiffAt {f : E → ℝ} {u : E}
    (hf_c2 : ContDiffAt ℝ 2 f u) :
    HasStrictFDerivAt (gradient f) (fderiv ℝ (gradient f) u) u :=
  (hf_c2.gradient_right (m := 1) le_rfl).hasStrictFDerivAt_fderiv one_ne_zero

/-- Strict Fréchet differentiability of the candidate conjugate gradient `gStar` at
`-gradient f u` with derivative `L.symm`, obtained from the Banach-space inverse function theorem
and injectivity of `-gradient f` on `interior K`. -/
theorem hasStrictFDerivAt_gStar_symm {K : ProperCone ℝ E} {f : E → ℝ}
    (hf_conv : StrictConvexOn ℝ (interior (K : Set E)) f)
    (hf_diff : DifferentiableOn ℝ f (interior (K : Set E)))
    {V : Set E} (hV : IsOpen V) {gStar : E → E}
    (hg : ∀ r ∈ V, -gStar r ∈ interior (K : Set E) ∧ -gradient f (-gStar r) = r)
    {u : E} (hu : u ∈ interior (K : Set E)) (huV : -gradient f u ∈ V)
    {L : E ≃L[ℝ] E} (hL : HasStrictFDerivAt (gradient f) (L : E →L[ℝ] E) u) :
    HasStrictFDerivAt gStar (L.symm : E →L[ℝ] E) (-gradient f u) := by
  let Φ : E → E := fun w ↦ -gradient f w
  let Lneg : E ≃L[ℝ] E := L.trans (ContinuousLinearEquiv.neg ℝ)
  have hΦ : HasStrictFDerivAt Φ (Lneg : E →L[ℝ] E) u := by
    convert hL.neg using 1
    ext v; rfl
  let Ψ : E → E := hΦ.localInverse Φ Lneg u
  have hΨ_mem : ∀ᶠ r in 𝓝 (Φ u), Ψ r ∈ interior (K : Set E) :=
    hΦ.localInverse_tendsto.eventually (isOpen_interior.mem_nhds hu)
  have hev : gStar =ᶠ[𝓝 (Φ u)] fun r ↦ -Ψ r := by
    filter_upwards [hV.mem_nhds huV, hΨ_mem, hΦ.eventually_right_inverse] with r hr hΨr hΦΨ
    obtain ⟨hgr_mem, hgr_eq⟩ := hg r hr
    have heq : -gStar r = Ψ r :=
      injOn_neg_gradient_of_strictConvexOn hf_conv hf_diff hgr_mem hΨr (hgr_eq.trans hΦΨ.symm)
    rw [← neg_eq_iff_eq_neg]; exact heq
  have hnegΨ : HasStrictFDerivAt (fun r ↦ -Ψ r) (L.symm : E →L[ℝ] E) (Φ u) := by
    convert hΦ.to_localInverse.neg using 1
    ext v; simp [Lneg]
  exact hnegΨ.congr_of_eventuallyEq hev.symm

/-- Directional derivative of `gStar` at `-gradient f u` along `x : E` equals `L.symm x`. -/
theorem hasDerivAt_gStar_line_symm {K : ProperCone ℝ E} {f : E → ℝ}
    (hf_conv : StrictConvexOn ℝ (interior (K : Set E)) f)
    (hf_diff : DifferentiableOn ℝ f (interior (K : Set E)))
    {V : Set E} (hV : IsOpen V) {gStar : E → E}
    (hg : ∀ r ∈ V, -gStar r ∈ interior (K : Set E) ∧ -gradient f (-gStar r) = r)
    {u : E} (hu : u ∈ interior (K : Set E)) (huV : -gradient f u ∈ V)
    {L : E ≃L[ℝ] E} (hL : HasStrictFDerivAt (gradient f) (L : E →L[ℝ] E) u) (x : E) :
    HasDerivAt (fun t : ℝ ↦ gStar (-gradient f u + t • x)) (L.symm x) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ -gradient f u + t • x) x 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add (-gradient f u)
  have hg' : HasFDerivAt gStar (L.symm : E →L[ℝ] E) (-gradient f u + (0 : ℝ) • x) := by
    simpa using (hasStrictFDerivAt_gStar_symm hf_conv hf_diff hV hg hu huV hL).hasFDerivAt
  simpa [Function.comp_def] using hg'.comp_hasDerivAt 0 hline

/-- Strict Fréchet differentiability of `gradient (conjBarrier K f)` at `-gradient f u` with
derivative `L.symm`. -/
theorem hasStrictFDerivAt_gradient_conjBarrier_symm {K : ProperCone ℝ E} {f : E → ℝ}
    (hf_conv : StrictConvexOn ℝ (interior (K : Set E)) f)
    (hf_diff : DifferentiableOn ℝ f (interior (K : Set E)))
    {V : Set E} (hV : IsOpen V) {gStar : E → E}
    (hg : ∀ r ∈ V, -gStar r ∈ interior (K : Set E) ∧ -gradient f (-gStar r) = r)
    (hg_cont : ContinuousOn gStar V)
    {u : E} (hu : u ∈ interior (K : Set E)) (huV : -gradient f u ∈ V)
    {L : E ≃L[ℝ] E} (hL : HasStrictFDerivAt (gradient f) (L : E →L[ℝ] E) u) :
    HasStrictFDerivAt (gradient (conjBarrier K f)) (L.symm : E →L[ℝ] E) (-gradient f u) := by
  have hev : gradient (conjBarrier K f) =ᶠ[𝓝 (-gradient f u)] gStar := by
    filter_upwards [hV.mem_nhds huV] with r hr
    exact gradient_conjBarrier_eq_of_continuousOn hf_conv hf_diff hV hg hg_cont hr
  exact (hasStrictFDerivAt_gStar_symm hf_conv hf_diff hV hg hu huV hL).congr_of_eventuallyEq
    hev.symm

/-- Inverse-Hessian operator identity:
`fderiv ℝ (gradient (conjBarrier K f)) (-gradient f u) = L.symm`. -/
theorem fderiv_gradient_conjBarrier_eq_symm {K : ProperCone ℝ E} {f : E → ℝ}
    (hf_conv : StrictConvexOn ℝ (interior (K : Set E)) f)
    (hf_diff : DifferentiableOn ℝ f (interior (K : Set E)))
    {V : Set E} (hV : IsOpen V) {gStar : E → E}
    (hg : ∀ r ∈ V, -gStar r ∈ interior (K : Set E) ∧ -gradient f (-gStar r) = r)
    (hg_cont : ContinuousOn gStar V)
    {u : E} (hu : u ∈ interior (K : Set E)) (huV : -gradient f u ∈ V)
    {L : E ≃L[ℝ] E} (hL : HasStrictFDerivAt (gradient f) (L : E →L[ℝ] E) u) :
    fderiv ℝ (gradient (conjBarrier K f)) (-gradient f u) = (L.symm : E →L[ℝ] E) :=
  (hasStrictFDerivAt_gradient_conjBarrier_symm hf_conv hf_diff hV hg hg_cont hu huV
    hL).hasFDerivAt.fderiv

/-- Directional evaluation of the inverse-Hessian operator identity:
`L.symm x = fderiv ℝ (gradient (conjBarrier K f)) (-gradient f u) x`. -/
theorem symm_eq_fderiv_gradient_conjBarrier_apply {K : ProperCone ℝ E} {f : E → ℝ}
    (hf_conv : StrictConvexOn ℝ (interior (K : Set E)) f)
    (hf_diff : DifferentiableOn ℝ f (interior (K : Set E)))
    {V : Set E} (hV : IsOpen V) {gStar : E → E}
    (hg : ∀ r ∈ V, -gStar r ∈ interior (K : Set E) ∧ -gradient f (-gStar r) = r)
    (hg_cont : ContinuousOn gStar V)
    {u : E} (hu : u ∈ interior (K : Set E)) (huV : -gradient f u ∈ V)
    {L : E ≃L[ℝ] E} (hL : HasStrictFDerivAt (gradient f) (L : E →L[ℝ] E) u) (x : E) :
    L.symm x = fderiv ℝ (gradient (conjBarrier K f)) (-gradient f u) x := by
  rw [fderiv_gradient_conjBarrier_eq_symm hf_conv hf_diff hV hg hg_cont hu huV hL]; rfl

end InverseHessian

section InverseHessianFiniteDim
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In finite dimension, a continuous linear endomorphism `H` admitting a continuous linear right
inverse `M` (`∀ x, H (M x) = x`) upgrades canonically to a continuous linear equivalence
`E ≃L[ℝ] E` with forward operator `H` and inverse operator `M`. -/
@[expose] def continuousLinearEquivOfRightInverse (H M : E →L[ℝ] E) (hHM : ∀ x : E, H (M x) = x) :
    E ≃L[ℝ] E where
  toLinearEquiv := LinearEquiv.ofLinearMap H.toLinearMap M.toLinearMap
    (LinearMap.ext hHM) (LinearMap.ext fun x ↦
      (LinearMap.injective_iff_surjective.mpr fun y ↦ ⟨M y, hHM y⟩) (hHM (H x)))
  continuous_toFun := H.continuous
  continuous_invFun := M.continuous

@[simp, grind =]
lemma coe_continuousLinearEquivOfRightInverse (H M : E →L[ℝ] E) (hHM : ∀ x : E, H (M x) = x) :
    (continuousLinearEquivOfRightInverse H M hHM : E →L[ℝ] E) = H :=
  rfl

@[simp, grind =]
lemma coe_symm_continuousLinearEquivOfRightInverse (H M : E →L[ℝ] E)
    (hHM : ∀ x : E, H (M x) = x) :
    ((continuousLinearEquivOfRightInverse H M hHM).symm : E →L[ℝ] E) = M :=
  rfl

@[simp, grind =]
lemma continuousLinearEquivOfRightInverse_apply (H M : E →L[ℝ] E) (hHM : ∀ x : E, H (M x) = x)
    (x : E) :
    continuousLinearEquivOfRightInverse H M hHM x = H x :=
  rfl

@[simp, grind =]
lemma continuousLinearEquivOfRightInverse_symm_apply (H M : E →L[ℝ] E)
    (hHM : ∀ x : E, H (M x) = x) (x : E) :
    (continuousLinearEquivOfRightInverse H M hHM).symm x = M x :=
  rfl

/-- Finite-dimensional inverse-Hessian theorem from a right inverse `M` of `H`: if
`HasStrictFDerivAt (gradient f) H u` and `∀ x, H (M x) = x`, then `M` is also a left inverse of
`H` (`∀ x, M (H x) = x`) and `fderiv ℝ (gradient (conjBarrier K f)) (-gradient f u) = M`. -/
theorem leftInverse_and_fderiv_gradient_conjBarrier_eq_of_rightInverse
    {K : ProperCone ℝ E} {f : E → ℝ}
    (hf_conv : StrictConvexOn ℝ (interior (K : Set E)) f)
    (hf_diff : DifferentiableOn ℝ f (interior (K : Set E)))
    {V : Set E} (hV : IsOpen V) {gStar : E → E}
    (hg : ∀ r ∈ V, -gStar r ∈ interior (K : Set E) ∧ -gradient f (-gStar r) = r)
    (hg_cont : ContinuousOn gStar V)
    {u : E} (hu : u ∈ interior (K : Set E)) (huV : -gradient f u ∈ V)
    {H M : E →L[ℝ] E} (hH : HasStrictFDerivAt (gradient f) H u) (hHM : ∀ x : E, H (M x) = x) :
    (∀ x : E, M (H x) = x) ∧
      fderiv ℝ (gradient (conjBarrier K f)) (-gradient f u) = M := by
  let L : E ≃L[ℝ] E := continuousLinearEquivOfRightInverse H M hHM
  exact ⟨fun x ↦ L.symm_apply_apply x,
    fderiv_gradient_conjBarrier_eq_symm hf_conv hf_diff hV hg hg_cont hu huV (L := L) hH⟩

/-- Finite-dimensional inverse-Hessian operator identity from `HasStrictFDerivAt (gradient f) H u`
and right-inverse `∀ x, H (M x) = x`. -/
theorem fderiv_gradient_conjBarrier_eq_of_rightInverse
    {K : ProperCone ℝ E} {f : E → ℝ}
    (hf_conv : StrictConvexOn ℝ (interior (K : Set E)) f)
    (hf_diff : DifferentiableOn ℝ f (interior (K : Set E)))
    {V : Set E} (hV : IsOpen V) {gStar : E → E}
    (hg : ∀ r ∈ V, -gStar r ∈ interior (K : Set E) ∧ -gradient f (-gStar r) = r)
    (hg_cont : ContinuousOn gStar V)
    {u : E} (hu : u ∈ interior (K : Set E)) (huV : -gradient f u ∈ V)
    {H M : E →L[ℝ] E} (hH : HasStrictFDerivAt (gradient f) H u) (hHM : ∀ x : E, H (M x) = x) :
    fderiv ℝ (gradient (conjBarrier K f)) (-gradient f u) = M :=
  (leftInverse_and_fderiv_gradient_conjBarrier_eq_of_rightInverse
    hf_conv hf_diff hV hg hg_cont hu huV hH hHM).2

/-- Finite-dimensional inverse-Hessian operator identity for `f` that is `C^2` at `u` when `M` is
a right inverse of `fderiv ℝ (gradient f) u`. -/
theorem fderiv_gradient_conjBarrier_eq_of_contDiffAt_of_rightInverse
    {K : ProperCone ℝ E} {f : E → ℝ}
    (hf_conv : StrictConvexOn ℝ (interior (K : Set E)) f)
    (hf_diff : DifferentiableOn ℝ f (interior (K : Set E)))
    {V : Set E} (hV : IsOpen V) {gStar : E → E}
    (hg : ∀ r ∈ V, -gStar r ∈ interior (K : Set E) ∧ -gradient f (-gStar r) = r)
    (hg_cont : ContinuousOn gStar V)
    {u : E} (hu : u ∈ interior (K : Set E)) (huV : -gradient f u ∈ V)
    (hf_c2 : ContDiffAt ℝ 2 f u)
    {M : E →L[ℝ] E} (hHM : ∀ x : E, fderiv ℝ (gradient f) u (M x) = x) :
    fderiv ℝ (gradient (conjBarrier K f)) (-gradient f u) = M :=
  fderiv_gradient_conjBarrier_eq_of_rightInverse hf_conv hf_diff hV hg hg_cont hu huV
    (hasStrictFDerivAt_gradient_of_contDiffAt hf_c2) hHM

/-- In finite dimension, any strictly positive-definite operator `H : E →L[ℝ] E`
(`∀ v ≠ 0, 0 < ⟪H v, v⟫_ℝ`) upgrades to a continuous linear equivalence `E ≃L[ℝ] E` whose
underlying continuous linear map is `H`. -/
@[expose] noncomputable def continuousLinearEquivOfInnerPos (H : E →L[ℝ] E)
    (hpos : ∀ v : E, v ≠ 0 → 0 < ⟪H v, v⟫_ℝ) : E ≃L[ℝ] E := by
  have hinj : Function.Injective H.toLinearMap := by
    intro x y hxy
    by_contra hne
    have h0 : H (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
    have hgt := hpos (x - y) (sub_ne_zero.mpr hne)
    rw [h0, inner_zero_left] at hgt
    exact lt_irrefl 0 hgt
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective H.toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact e.toContinuousLinearEquiv

@[simp, grind =]
lemma coe_continuousLinearEquivOfInnerPos (H : E →L[ℝ] E)
    (hpos : ∀ v : E, v ≠ 0 → 0 < ⟪H v, v⟫_ℝ) :
    (continuousLinearEquivOfInnerPos H hpos : E →L[ℝ] E) = H := by
  ext v; rfl

end InverseHessianFiniteDim

/-! ### 5. Nonnegative orthant logarithmic barrier witness -/

section OrthantWitness

/-- Standard logarithmic barrier `w ↦ -∑ i : Fin d, Real.log (w.ofLp i)` on the Euclidean space
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def orthantLogBarrier (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -∑ i : Fin d, Real.log (w.ofLp i)

/-- Definitional equality for `PaperLib.Conic.orthantLogBarrier`. -/
lemma orthantLogBarrier_def (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    orthantLogBarrier d w = -∑ i : Fin d, Real.log (w.ofLp i) :=
  rfl

/-- `orthantLogBarrier d` is `d`-logarithmically homogeneous on the interior of the nonnegative
orthant `ProperCone.nonnegOrthant (Fin d)`. -/
theorem isLogHomogeneousOn_orthantLogBarrier (d : ℕ) :
    IsLogHomogeneousOn (d : ℝ) (orthantLogBarrier d)
      (interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))) := by
  intro w hw θ hθ
  rw [ProperCone.mem_interior_nonnegOrthant_iff] at hw ⊢
  refine ⟨fun i ↦ mul_pos hθ (hw i), ?_⟩
  simp only [orthantLogBarrier_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ i : Fin d, Real.log (θ * w.ofLp i) =
      (d : ℝ) * Real.log θ + ∑ i : Fin d, Real.log (w.ofLp i) := by
    calc ∑ i : Fin d, Real.log (θ * w.ofLp i)
        = ∑ i : Fin d, (Real.log θ + Real.log (w.ofLp i)) :=
          Finset.sum_congr rfl fun i _ ↦ Real.log_mul hθ.ne' (hw i).ne'
      _ = (∑ _ : Fin d, Real.log θ) + ∑ i : Fin d, Real.log (w.ofLp i) :=
          Finset.sum_add_distrib
      _ = (d : ℝ) * Real.log θ + ∑ i : Fin d, Real.log (w.ofLp i) := by
          simp
  rw [hsum]; ring

/-- `orthantLogBarrier d` is `C^n` (smooth of any order `n`) on the interior of
`ProperCone.nonnegOrthant (Fin d)`. -/
theorem contDiffOn_orthantLogBarrier (d : ℕ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (orthantLogBarrier d)
      (interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hsum : ContDiffOn ℝ n (fun w : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, Real.log (w.ofLp i))
      (interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))) :=
    ContDiffOn.sum fun i _ ↦
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i).contDiff.contDiffOn).log fun w hw ↦
        ((ProperCone.mem_interior_nonnegOrthant_iff.mp hw) i).ne'
  exact hsum.neg

/-- `orthantLogBarrier d` is Fréchet differentiable on the interior of
`ProperCone.nonnegOrthant (Fin d)`. -/
theorem differentiableOn_orthantLogBarrier (d : ℕ) :
    DifferentiableOn ℝ (orthantLogBarrier d)
      (interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))) :=
  (contDiffOn_orthantLogBarrier d (n := 1)).differentiableOn one_ne_zero

/-- `orthantLogBarrier d` is strictly convex on the interior of
`ProperCone.nonnegOrthant (Fin d)`. -/
theorem strictConvexOn_orthantLogBarrier (d : ℕ) :
    StrictConvexOn ℝ (interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d))))
      (orthantLogBarrier d) := by
  refine ⟨(ProperCone.nonnegOrthant (Fin d)).convex.interior, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  rw [ProperCone.mem_interior_nonnegOrthant_iff] at hx hy
  have hex : ∃ i₀ : Fin d, x.ofLp i₀ ≠ y.ofLp i₀ := by
    by_contra h
    push Not at h
    exact hxy ((WithLp.equiv 2 (Fin d → ℝ)).injective (funext h))
  obtain ⟨i₀, hi₀⟩ := hex
  have hneg_log : StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun t ↦ -Real.log t) :=
    strictConcaveOn_log_Ioi.neg
  have hle : ∀ i : Fin d,
      -Real.log (a * x.ofLp i + b * y.ofLp i) ≤
        a * (-Real.log (x.ofLp i)) + b * (-Real.log (y.ofLp i)) := fun i ↦
    hneg_log.convexOn.2 (hx i) (hy i) ha.le hb.le hab
  have hlt : -Real.log (a * x.ofLp i₀ + b * y.ofLp i₀) <
      a * (-Real.log (x.ofLp i₀)) + b * (-Real.log (y.ofLp i₀)) :=
    hneg_log.2 (hx i₀) (hy i₀) hi₀ ha hb hab
  have hsum_lt := Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hlt⟩
  simpa only [orthantLogBarrier_def, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib] using hsum_lt

private lemma hasFDerivAt_orthantLogBarrier_aux {d : ℕ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))) :
    HasFDerivAt (orthantLogBarrier d)
      (-∑ i : Fin d, (w.ofLp i)⁻¹ • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i) w := by
  have hpos := ProperCone.mem_interior_nonnegOrthant_iff.mp hw
  have hsum : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, Real.log (z.ofLp i))
      (∑ i : Fin d, (w.ofLp i)⁻¹ • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i) w := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i)
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i) w :=
      PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 w i
    exact (Real.hasDerivAt_log (hpos i).ne').comp_hasFDerivAt w hproj
  exact hsum.fun_neg

private lemma iteratedFDeriv_two_three_orthantLogBarrier {d : ℕ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d))))
    (h : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ 2 (orthantLogBarrier d) w ![h, h] =
        ∑ i : Fin d, (h.ofLp i / w.ofLp i) ^ 2 ∧
      iteratedFDeriv ℝ 3 (orthantLogBarrier d) w (fun _ ↦ h) =
        -2 * ∑ i : Fin d, (h.ofLp i / w.ofLp i) ^ 3 := by
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))
  have hU : IsOpen U := isOpen_interior
  have hc3 : ContDiffAt ℝ 3 (orthantLogBarrier d) w :=
    (contDiffOn_orthantLogBarrier d (n := 3)).contDiffAt (hU.mem_nhds hw)
  have hd2_at : ∀ z ∈ U, DifferentiableAt ℝ (iteratedFDeriv ℝ 1 (orthantLogBarrier d)) z :=
    fun z hz ↦ (((contDiffOn_orthantLogBarrier d (n := 3)).contDiffAt (hU.mem_nhds hz)).of_le
      (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).differentiableAt_iteratedFDeriv (by norm_num)
  have hd3_at : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 (orthantLogBarrier d)) w :=
    hc3.differentiableAt_iteratedFDeriv (by norm_num)
  have hf1 : ∀ z ∈ U, iteratedFDeriv ℝ 1 (orthantLogBarrier d) z (Fin.tail ![h, h]) =
      -∑ i : Fin d, h.ofLp i * (z.ofLp i)⁻¹ := by
    intro z hz
    rw [iteratedFDeriv_one_apply, (hasFDerivAt_orthantLogBarrier_aux hz).fderiv]
    simp [mul_comm]
  have hf2 : ∀ z ∈ U, iteratedFDeriv ℝ 2 (orthantLogBarrier d) z ![h, h] =
      ∑ i : Fin d, (h.ofLp i) ^ 2 * ((z.ofLp i) ^ 2)⁻¹ := by
    intro z hz
    rw [(hd2_at z hz).iteratedFDeriv_succ_apply_left']
    have hev1 : (fun y ↦ iteratedFDeriv ℝ 1 (orthantLogBarrier d) y (Fin.tail ![h, h])) =ᶠ[𝓝 z]
        fun y ↦ -∑ i : Fin d, h.ofLp i * (y.ofLp i)⁻¹ := by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact hf1 y hy
    have hz_pos := ProperCone.mem_interior_nonnegOrthant_iff.mp hz
    have hder1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦
        -∑ i : Fin d, h.ofLp i * (y.ofLp i)⁻¹)
        (-∑ i : Fin d, -(h.ofLp i * ((z.ofLp i) ^ 2)⁻¹) •
          PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i) z := by
      refine (HasFDerivAt.fun_sum fun i _ ↦ ?_).fun_neg
      have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i)
          (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i) z :=
        PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 z i
      have hinv : HasFDerivAt ((fun t : ℝ ↦ h.ofLp i * t⁻¹) ∘
          fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i)
          ((h.ofLp i * -((z.ofLp i) ^ 2)⁻¹) •
            PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i) z :=
        ((hasDerivAt_inv (hz_pos i).ne').const_mul (h.ofLp i)).comp_hasFDerivAt z hproj
      exact (show HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ h.ofLp i * (y.ofLp i)⁻¹)
        (-(h.ofLp i * ((z.ofLp i) ^ 2)⁻¹) •
          PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i) z from
        hinv.congr_fderiv (by ext v; simp))
    rw [hev1.fderiv_eq, hder1.fderiv]
    simp only [Matrix.cons_val_zero, neg_apply, sum_apply, smul_apply, PiLp.proj_apply,
      smul_eq_mul]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨(hf2 w hw).trans (Finset.sum_congr rfl fun i _ ↦ by rw [div_pow, div_eq_mul_inv]), ?_⟩
  rw [hd3_at.iteratedFDeriv_succ_apply_left']
  have htail : Fin.tail (fun _ : Fin 3 ↦ h) = ![h, h] := by
    ext j; fin_cases j <;> rfl
  rw [htail]
  have hev2 : (fun y ↦ iteratedFDeriv ℝ 2 (orthantLogBarrier d) y ![h, h]) =ᶠ[𝓝 w]
      fun y ↦ ∑ i : Fin d, (h.ofLp i) ^ 2 * ((y.ofLp i) ^ 2)⁻¹ := by
    filter_upwards [hU.mem_nhds hw] with y hy
    exact hf2 y hy
  have hw_pos := ProperCone.mem_interior_nonnegOrthant_iff.mp hw
  have hder2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin d, (h.ofLp i) ^ 2 * ((y.ofLp i) ^ 2)⁻¹)
      (∑ i : Fin d, ((h.ofLp i) ^ 2 * (-(2 * w.ofLp i) / ((w.ofLp i) ^ 2) ^ 2)) •
        PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i) w := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i)
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i) w :=
      PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 w i
    have hsq_inv : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-(2 * w.ofLp i) / ((w.ofLp i) ^ 2) ^ 2)
        (w.ofLp i) := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * w.ofLp i) (w.ofLp i) := by
        simpa using hasDerivAt_pow 2 (w.ofLp i)
      exact hsq.inv (pow_ne_zero 2 (hw_pos i).ne')
    have hcomp : HasFDerivAt ((fun t : ℝ ↦ (h.ofLp i) ^ 2 * (t ^ 2)⁻¹) ∘
        fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i)
        (((h.ofLp i) ^ 2 * (-(2 * w.ofLp i) / ((w.ofLp i) ^ 2) ^ 2)) •
          PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i) w :=
      (hsq_inv.const_mul ((h.ofLp i) ^ 2)).comp_hasFDerivAt w hproj
    exact hcomp
  rw [hev2.fderiv_eq, hder2.fderiv]
  simp only [sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hwi : w.ofLp i ≠ 0 := (hw_pos i).ne'
  field_simp [hwi]

/-- `orthantLogBarrier d` is standard self-concordant on the interior of
`ProperCone.nonnegOrthant (Fin d)`. -/
theorem isSelfConcordantOn_orthantLogBarrier (d : ℕ) :
    IsSelfConcordantOn (orthantLogBarrier d)
      (interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))) := by
  refine ⟨(strictConvexOn_orthantLogBarrier d).convexOn, contDiffOn_orthantLogBarrier d,
    fun w hw h ↦ ?_⟩
  obtain ⟨h2, h3⟩ := iteratedFDeriv_two_three_orthantLogBarrier hw h
  rw [h2, h3]
  set S : ℝ := ∑ i : Fin d, (h.ofLp i / w.ofLp i) ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have habs_le : |-2 * ∑ i : Fin d, (h.ofLp i / w.ofLp i) ^ 3| ≤
      2 * ∑ i : Fin d, |h.ofLp i / w.ofLp i| ^ 3 := by
    rw [abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0), neg_neg]
    exact mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs (fun i : Fin d ↦ (h.ofLp i / w.ofLp i) ^ 3)
        Finset.univ).trans_eq (Finset.sum_congr rfl fun i _ ↦ abs_pow _ 3)) zero_le_two
  have hterm : ∀ i : Fin d, |h.ofLp i / w.ofLp i| ≤ Real.sqrt S := fun i ↦ by
    have hle : |h.ofLp i / w.ofLp i| ^ 2 ≤ S := by
      rw [sq_abs]
      exact Finset.single_le_sum (f := fun j : Fin d ↦ (h.ofLp j / w.ofLp j) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hle
  have hsum_cube : ∑ i : Fin d, |h.ofLp i / w.ofLp i| ^ 3 ≤ S * Real.sqrt S := by
    calc ∑ i : Fin d, |h.ofLp i / w.ofLp i| ^ 3
        ≤ ∑ i : Fin d, (h.ofLp i / w.ofLp i) ^ 2 * Real.sqrt S := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc |h.ofLp i / w.ofLp i| ^ 3
              = |h.ofLp i / w.ofLp i| ^ 2 * |h.ofLp i / w.ofLp i| := by ring
            _ = (h.ofLp i / w.ofLp i) ^ 2 * |h.ofLp i / w.ofLp i| := by rw [sq_abs]
            _ ≤ (h.ofLp i / w.ofLp i) ^ 2 * Real.sqrt S :=
              mul_le_mul_of_nonneg_left (hterm i) (sq_nonneg _)
      _ = S * Real.sqrt S := by rw [← Finset.sum_mul]
  have hrpow : S * Real.sqrt S = S ^ ((3 : ℝ) / 2) := by
    calc S * Real.sqrt S
        = S ^ (1 : ℝ) * S ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = S ^ ((1 : ℝ) + (1 : ℝ) / 2) := (Real.rpow_add' hS_nonneg (by norm_num)).symm
      _ = S ^ ((3 : ℝ) / 2) := by norm_num
  linarith

/-- For every `d ≥ 1` (`[NeZero d]`), `orthantLogBarrier d` is a `d`-logarithmically homogeneous
self-concordant barrier (`IsLHSCB`) for the regular nonnegative orthant
`ProperCone.nonnegOrthant (Fin d)`. -/
theorem isLHSCB_orthantLogBarrier (d : ℕ) [NeZero d] :
    IsLHSCB (d : ℝ) (ProperCone.nonnegOrthant (Fin d)) (orthantLogBarrier d) := by
  refine ⟨Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne d)),
    isSelfConcordantOn_orthantLogBarrier d, isLogHomogeneousOn_orthantLogBarrier d, ?_⟩
  intro x hx
  rw [frontier, (ProperCone.nonnegOrthant (Fin d)).isClosed.closure_eq] at hx
  obtain ⟨hxK, hx_not_int⟩ := hx
  rw [ProperCone.mem_interior_nonnegOrthant_iff] at hx_not_int
  push Not at hx_not_int
  obtain ⟨i₀, hi₀_le⟩ := hx_not_int
  have hi₀_eq : x.ofLp i₀ = 0 := le_antisymm hi₀_le (hxK i₀)
  have htend_i₀ : Tendsto (fun w : EuclideanSpace ℝ (Fin d) ↦ -Real.log (w.ofLp i₀))
      (nhdsWithin x (interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))))
      atTop := by
    have hcoord : Tendsto (fun w : EuclideanSpace ℝ (Fin d) ↦ w.ofLp i₀)
        (nhdsWithin x
          (interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))))
        (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun w : EuclideanSpace ℝ (Fin d) ↦ w.ofLp i₀) x :=
          (PiLp.continuous_apply 2 _ i₀).continuousAt
        simpa [hi₀_eq] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun w hw ↦
          (ProperCone.mem_interior_nonnegOrthant_iff.mp hw) i₀
    exact Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hcoord)
  have hrest_bdd : ∀ᶠ w in nhdsWithin x
      (interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))),
      (∑ j ∈ Finset.univ.erase i₀, -Real.log (x.ofLp j + 1)) ≤
        ∑ j ∈ Finset.univ.erase i₀, -Real.log (w.ofLp j) := by
    have hall : ∀ j : Fin d, ∀ᶠ w in nhdsWithin x
        (interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))),
        w.ofLp j < x.ofLp j + 1 := fun j ↦ by
      have hc : ContinuousAt (fun w : EuclideanSpace ℝ (Fin d) ↦ w.ofLp j) x :=
        (PiLp.continuous_apply 2 _ j).continuousAt
      exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds (by linarith))
    filter_upwards [eventually_nhdsWithin_of_forall fun w hw ↦
      ProperCone.mem_interior_nonnegOrthant_iff.mp hw, Filter.eventually_all.mpr hall] with w hw hlt
    refine Finset.sum_le_sum fun j _ ↦ neg_le_neg ?_
    exact Real.log_le_log (hw j) (hlt j).le
  rw [Filter.tendsto_atTop] at htend_i₀ ⊢
  intro B
  set C : ℝ := ∑ j ∈ Finset.univ.erase i₀, -Real.log (x.ofLp j + 1)
  filter_upwards [htend_i₀ (B - C), hrest_bdd] with w hw1 hw2
  have hsplit : orthantLogBarrier d w =
      (-Real.log (w.ofLp i₀)) + ∑ j ∈ Finset.univ.erase i₀, -Real.log (w.ofLp j) := by
    rw [orthantLogBarrier_def, ← Finset.sum_neg_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  linarith

/-- Sharpness of `[NeZero d]` in `PaperLib.Conic.isLHSCB_orthantLogBarrier`: at `d = 0`, `0`
violates the `1 ≤ ν` requirement of `PaperLib.Conic.IsLHSCB`. -/
theorem not_isLHSCB_orthantLogBarrier_zero :
    ¬ IsLHSCB (0 : ℝ) (ProperCone.nonnegOrthant (Fin 0)) (orthantLogBarrier 0) :=
  fun h ↦ by linarith [h.one_le]

/-- Pointwise gradient of `orthantLogBarrier d` at
`w ∈ interior (ProperCone.nonnegOrthant (Fin d))`. -/
theorem hasGradientAt_orthantLogBarrier {d : ℕ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))) :
    HasGradientAt (orthantLogBarrier d) (WithLp.toLp 2 fun i : Fin d ↦ -(w.ofLp i)⁻¹) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_orthantLogBarrier_aux hw).congr_fderiv ?_
  ext v
  simp [PiLp.inner_apply, mul_comm]

/-- Gradient vector formula for `orthantLogBarrier d` on the interior of the nonnegative orthant. -/
theorem gradient_orthantLogBarrier {d : ℕ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))) :
    gradient (orthantLogBarrier d) w = WithLp.toLp 2 fun i : Fin d ↦ -(w.ofLp i)⁻¹ :=
  (hasGradientAt_orthantLogBarrier hw).gradient

/-- Coordinatewise gradient formula `(gradient (orthantLogBarrier d) w).ofLp i = -(w.ofLp i)⁻¹` on
the interior of the nonnegative orthant. -/
@[simp, grind =]
theorem gradient_orthantLogBarrier_apply {d : ℕ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d))))
    (i : Fin d) :
    (gradient (orthantLogBarrier d) w).ofLp i = -(w.ofLp i)⁻¹ := by
  rw [gradient_orthantLogBarrier hw, WithLp.ofLp_toLp]

/-- First-order Euler pairing `⟪-gradient (orthantLogBarrier d) w, w⟫_ℝ = d` on the interior of
the nonnegative orthant. -/
theorem inner_neg_gradient_orthantLogBarrier {d : ℕ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))) :
    ⟪-gradient (orthantLogBarrier d) w, w⟫_ℝ = (d : ℝ) :=
  (isLogHomogeneousOn_orthantLogBarrier d).inner_neg_gradient_eq hw
    ((differentiableOn_orthantLogBarrier d).differentiableAt (isOpen_interior.mem_nhds hw))

private lemma orthantCandidateGrad_mem_and_eq {d : ℕ} {r : EuclideanSpace ℝ (Fin d)}
    (hr : r ∈ interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))) :
    -(WithLp.toLp 2 fun i : Fin d ↦ -(r.ofLp i)⁻¹) ∈
        interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d))) ∧
      -gradient (orthantLogBarrier d) (-(WithLp.toLp 2 fun i : Fin d ↦ -(r.ofLp i)⁻¹)) = r := by
  have hr_pos := ProperCone.mem_interior_nonnegOrthant_iff.mp hr
  have hmem : -(WithLp.toLp 2 fun i : Fin d ↦ -(r.ofLp i)⁻¹) ∈
      interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [ProperCone.mem_interior_nonnegOrthant_iff]
    intro i
    simp [inv_pos.mpr (hr_pos i)]
  refine ⟨hmem, (WithLp.equiv 2 (Fin d → ℝ)).injective (funext fun i ↦ ?_)⟩
  change (-gradient (orthantLogBarrier d) _).ofLp i = r.ofLp i
  rw [WithLp.ofLp_neg, Pi.neg_apply, gradient_orthantLogBarrier_apply hmem i]
  simp

private lemma continuousOn_orthantCandidateGrad (d : ℕ) :
    ContinuousOn (fun r : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 fun i : Fin d ↦ -(r.ofLp i)⁻¹)
      (interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hpi : ContinuousOn (fun r : EuclideanSpace ℝ (Fin d) ↦ fun i : Fin d ↦ -(r.ofLp i)⁻¹)
      (interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))) :=
    continuousOn_pi.mpr fun i ↦
      ((PiLp.continuous_apply 2 _ i).continuousOn.inv₀ fun r hr ↦
        ((ProperCone.mem_interior_nonnegOrthant_iff.mp hr) i).ne').neg
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous.comp_continuousOn hpi

/-- Closed-form conic conjugate barrier of `orthantLogBarrier d` on the interior of the nonnegative
orthant: `f^*(r) = -d - ∑ i, Real.log (r.ofLp i)`. -/
theorem conjBarrier_orthantLogBarrier {d : ℕ} {r : EuclideanSpace ℝ (Fin d)}
    (hr : r ∈ interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))) :
    conjBarrier (ProperCone.nonnegOrthant (Fin d)) (orthantLogBarrier d) r =
      -(d : ℝ) - ∑ i : Fin d, Real.log (r.ofLp i) := by
  obtain ⟨hmem, hstat⟩ := orthantCandidateGrad_mem_and_eq hr
  rw [conjBarrier_eq_neg_sub_of_isLogHomogeneousOn (strictConvexOn_orthantLogBarrier d)
    (differentiableOn_orthantLogBarrier d) (isLogHomogeneousOn_orthantLogBarrier d) hmem hstat,
    orthantLogBarrier_def]
  simp only [WithLp.ofLp_neg, Pi.neg_apply, neg_neg, Real.log_inv, Finset.sum_neg_distrib]

/-- Closed-form gradient of the conic conjugate barrier of `orthantLogBarrier d` on the interior
of the nonnegative orthant. -/
theorem gradient_conjBarrier_orthantLogBarrier {d : ℕ} {r : EuclideanSpace ℝ (Fin d)}
    (hr : r ∈ interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))) :
    gradient (conjBarrier (ProperCone.nonnegOrthant (Fin d)) (orthantLogBarrier d)) r =
      WithLp.toLp 2 fun i : Fin d ↦ -(r.ofLp i)⁻¹ :=
  gradient_conjBarrier_eq_of_continuousOn (strictConvexOn_orthantLogBarrier d)
    (differentiableOn_orthantLogBarrier d) isOpen_interior
    (fun _ hz ↦ orthantCandidateGrad_mem_and_eq hz) (continuousOn_orthantCandidateGrad d) hr

/-- Coordinatewise gradient formula for the conic conjugate barrier of `orthantLogBarrier d`:
`(gradient f^* r)_i = -(r_i)⁻¹`. -/
@[simp, grind =]
theorem gradient_conjBarrier_orthantLogBarrier_apply {d : ℕ} {r : EuclideanSpace ℝ (Fin d)}
    (hr : r ∈ interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d))))
    (i : Fin d) :
    (gradient (conjBarrier (ProperCone.nonnegOrthant (Fin d)) (orthantLogBarrier d)) r).ofLp i =
      -(r.ofLp i)⁻¹ := by
  rw [gradient_conjBarrier_orthantLogBarrier hr, WithLp.ofLp_toLp]

/-- Diagonal continuous linear endomorphism `(x_i) ↦ (c_i * x_i)` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def orthantDiagCLM {d : ℕ} (c : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin d ↦
      c i • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i)

/-- Definitional equality for `PaperLib.Conic.orthantDiagCLM`. -/
lemma orthantDiagCLM_def {d : ℕ} (c : Fin d → ℝ) :
    orthantDiagCLM c =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin d ↦
          c i • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i) :=
  rfl

@[simp, grind =]
lemma orthantDiagCLM_apply {d : ℕ} (c : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (orthantDiagCLM c x).ofLp i = c i * x.ofLp i :=
  rfl

private lemma hasStrictFDerivAt_gradient_orthantLogBarrier {d : ℕ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))) :
    HasStrictFDerivAt (gradient (orthantLogBarrier d))
      (orthantDiagCLM fun i ↦ ((w.ofLp i) ^ 2)⁻¹) w := by
  have hev : gradient (orthantLogBarrier d) =ᶠ[𝓝 w]
      fun z : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 fun i : Fin d ↦ -(z.ofLp i)⁻¹ := by
    filter_upwards [isOpen_interior.mem_nhds hw] with z hz
    exact gradient_orthantLogBarrier hz
  have hstrict : HasStrictFDerivAt
      (fun z : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 fun i : Fin d ↦ -(z.ofLp i)⁻¹)
      (orthantDiagCLM fun i ↦ ((w.ofLp i) ^ 2)⁻¹) w := by
    rw [hasStrictFDerivAt_piLp]
    intro i
    have hwi : w.ofLp i ≠ 0 := ((ProperCone.mem_interior_nonnegOrthant_iff.mp hw) i).ne'
    have hinv : HasStrictDerivAt (fun t : ℝ ↦ -t⁻¹) (((w.ofLp i) ^ 2)⁻¹) (w.ofLp i) := by
      simpa [neg_div, div_eq_mul_inv] using (hasStrictDerivAt_inv hwi).fun_neg
    have hcomp : HasStrictFDerivAt ((fun t : ℝ ↦ -t⁻¹) ∘
        fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i)
        (((w.ofLp i) ^ 2)⁻¹ • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i) w :=
      hinv.comp_hasStrictFDerivAt w (PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) 2 w i)
    exact hcomp.congr_fderiv (by ext v; simp [orthantDiagCLM])
  exact hstrict.congr_of_eventuallyEq hev.symm

/-- Canonical Hessian equivalence `∇²f(w) : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)`
of `orthantLogBarrier d` at `w ∈ interior (ProperCone.nonnegOrthant (Fin d))`, constructed via
`PaperLib.Conic.continuousLinearEquivOfRightInverse`. -/
@[expose] noncomputable def orthantHessianEquiv {d : ℕ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  continuousLinearEquivOfRightInverse
    (orthantDiagCLM fun i ↦ ((w.ofLp i) ^ 2)⁻¹)
    (orthantDiagCLM fun i ↦ (w.ofLp i) ^ 2)
    (fun x ↦ (WithLp.equiv 2 (Fin d → ℝ)).injective <| funext fun i ↦ by
      have hwi : w.ofLp i ≠ 0 := ((ProperCone.mem_interior_nonnegOrthant_iff.mp hw) i).ne'
      change ((w.ofLp i) ^ 2)⁻¹ * ((w.ofLp i) ^ 2 * x.ofLp i) = x.ofLp i
      field_simp [hwi])

/-- Coordinatewise action of `(orthantHessianEquiv hw).symm`: `((∇²f(w))⁻¹ x)_i = w_i^2 * x_i`. -/
@[simp, grind =]
theorem orthantHessianEquiv_symm_apply {d : ℕ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d))))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ((orthantHessianEquiv hw).symm x).ofLp i = (w.ofLp i) ^ 2 * x.ofLp i := by
  simp [orthantHessianEquiv]

/-- `(orthantHessianEquiv hw : _ →L[ℝ] _)` equals `fderiv ℝ (gradient (orthantLogBarrier d)) w`. -/
theorem coe_orthantHessianEquiv_eq_fderiv_gradient {d : ℕ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))) :
    (orthantHessianEquiv hw : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
      fderiv ℝ (gradient (orthantLogBarrier d)) w :=
  (hasStrictFDerivAt_gradient_orthantLogBarrier hw).hasFDerivAt.fderiv.symm

/-- Inverse-Hessian action on the nonnegative orthant via
`fderiv_gradient_conjBarrier_eq_of_rightInverse`:
`(D(∇f^*)(-∇f(w))[x])_i = w_i^2 * x_i` for every `w ∈ interior (ProperCone.nonnegOrthant (Fin d))`
and `x : EuclideanSpace ℝ (Fin d)`. -/
theorem fderiv_gradient_conjBarrier_orthantLogBarrier_apply {d : ℕ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d))))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (fderiv ℝ (gradient (conjBarrier (ProperCone.nonnegOrthant (Fin d)) (orthantLogBarrier d)))
        (-gradient (orthantLogBarrier d) w) x).ofLp i =
      (w.ofLp i) ^ 2 * x.ofLp i := by
  have hwV : -gradient (orthantLogBarrier d) w ∈
      interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [ProperCone.mem_interior_nonnegOrthant_iff]
    intro j
    have hwj := (ProperCone.mem_interior_nonnegOrthant_iff.mp hw) j
    rw [WithLp.ofLp_neg, Pi.neg_apply, gradient_orthantLogBarrier_apply hw j, neg_neg]
    exact inv_pos.mpr hwj
  have heq := fderiv_gradient_conjBarrier_eq_symm
    (strictConvexOn_orthantLogBarrier d) (differentiableOn_orthantLogBarrier d) isOpen_interior
    (fun _ hz ↦ orthantCandidateGrad_mem_and_eq hz) (continuousOn_orthantCandidateGrad d)
    hw hwV (L := orthantHessianEquiv hw) (hasStrictFDerivAt_gradient_orthantLogBarrier hw)
  rw [heq]
  exact orthantHessianEquiv_symm_apply hw x i

end OrthantWitness

end PaperLib.Conic
