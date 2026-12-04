module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Smooth Post-Optimal Sensitivity and Unique-Minimizer Continuity

This module develops the topological and differential foundations of parametric post-optimal
sensitivity analysis on topological, Banach, and Hilbert spaces:

1. **Berge unique-minimizer continuity** on compact feasible sets in arbitrary topological spaces.
2. **Banach and Hilbert partial optimality operators**: `paramPartialFDerivM`, `paramHessianM`,
   `paramMixedFDeriv`, `postOptimalSensitivity`, and their Fréchet–Riesz Hilbert counterparts
   `paramGradM`, `paramHessianOp`, and `paramMixedGradOp`, with Lax–Milgram coercive and
   finite-dimensional positive-definite invertibility criteria.
3. **Fiacco–Bonnans–Shapiro smooth post-optimal sensitivity** via the Banach-space `C^n` Implicit
   Function Theorem (`exists_isOpen_contDiffOn_eq_of_stationary_continuousWithinAt`,
   `hasFDerivWithinAt_postOptimalSensitivity`, `hasStrictFDerivAt_postOptimalSensitivity`,
   `contDiffWithinAt_of_stationary_continuousWithinAt`, `contDiffOn_of_unique_isMinOn_compact`).
4. **Affine parameter-segment homotopy IVP** (`affineSegment`, `sensitivityHomotopyField`,
   `hasDerivWithinAt_comp_affineSegment`) and Grönwall trajectory uniqueness on Lipschitz tubes
   (`eqOn_Icc_of_sensitivity_ivp_tube`).
5. **Non-vacuity and hypothesis-sharpness witnesses** on `ℝ × ℝ`: strongly convex quadratic
   post-optimal sensitivity, singular-Hessian non-differentiability for
   `J(m, θ) = m ^ 4 / 4 - (θ - 1) * m` at `θ = 1`, and open-interval minimizer jump discontinuity
   under boundary competition for `J(m, θ) = 3 * m ^ 4 - 4 * (5 - 2 * θ) * m ^ 3 +
   6 * (3 - θ) * (2 - θ) * m ^ 2` on `(-2, 2)`.

## Main declarations

- `PaperLib.Optimization.continuousWithinAt_of_unique_isMinOn_compact`,
  `PaperLib.Optimization.continuousOn_of_unique_isMinOn_compact`,
  `PaperLib.Optimization.continuous_of_unique_isMinOn_compact`
- `PaperLib.Optimization.paramPartialFDerivM`, `PaperLib.Optimization.paramHessianM`,
  `PaperLib.Optimization.paramMixedFDeriv`, `PaperLib.Optimization.postOptimalSensitivity`,
  `PaperLib.Optimization.paramGradM`, `PaperLib.Optimization.paramHessianOp`,
  `PaperLib.Optimization.paramMixedGradOp`,
  `PaperLib.Optimization.paramHessianM_eq_toDual_comp_paramHessianOp`,
  `PaperLib.Optimization.paramMixedFDeriv_eq_toDual_comp_paramMixedGradOp`,
  `PaperLib.Optimization.isInvertible_paramHessianOp_iff`,
  `PaperLib.Optimization.postOptimalSensitivity_eq_neg_hessianOp_inverse_comp`,
  `PaperLib.Optimization.isInvertible_paramHessianOp_of_coercive`,
  `PaperLib.Optimization.isInvertible_paramHessianOp_of_pos_inner`
- `PaperLib.Optimization.paramPartialFDerivM_eq_zero_of_isLocalMin`,
  `PaperLib.Optimization.paramPartialFDerivM_eq_zero_of_isMinOn_isOpen`,
  `PaperLib.Optimization.exists_isOpen_contDiffOn_eq_of_stationary_continuousWithinAt`,
  `PaperLib.Optimization.hasFDerivWithinAt_postOptimalSensitivity`,
  `PaperLib.Optimization.hasStrictFDerivAt_postOptimalSensitivity`,
  `PaperLib.Optimization.contDiffWithinAt_of_stationary_continuousWithinAt`,
  `PaperLib.Optimization.contDiffOn_of_unique_isMinOn_compact`
- `PaperLib.Optimization.affineSegment`, `PaperLib.Optimization.sensitivityHomotopyField`,
  `PaperLib.Optimization.hasDerivWithinAt_comp_affineSegment`,
  `PaperLib.Optimization.eqOn_Icc_of_sensitivity_ivp_tube`
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology InnerProductSpace Gradient

namespace PaperLib.Optimization

/-! ### 1. Berge Unique-Minimizer Continuity on Compact Feasible Sets -/

section BergeUniqueArgmin

variable {E Θ : Type*} [TopologicalSpace E] [TopologicalSpace Θ]

/-- Continuity within `S` at `θ₀` of a unique minimizer selection `mStar : Θ → E` on a compact
feasible set `K ⊆ E` for a functional `J : E × Θ → ℝ` continuous on `K ×ˢ S`. No countability or
separation assumptions are imposed on `E` or `Θ`. -/
theorem continuousWithinAt_of_unique_isMinOn_compact
    {J : E × Θ → ℝ} {K : Set E} {S : Set Θ} {mStar : Θ → E} {θ₀ : Θ}
    (hK : IsCompact K) (hθ₀ : θ₀ ∈ S) (hJ : ContinuousOn J (K ×ˢ S))
    (hmem : ∀ θ ∈ S, mStar θ ∈ K)
    (hmin : ∀ θ ∈ S, IsMinOn (fun m ↦ J (m, θ)) K (mStar θ))
    (huniq : ∀ θ ∈ S, ∀ m ∈ K, IsMinOn (fun m' ↦ J (m', θ)) K m → m = mStar θ) :
    ContinuousWithinAt mStar S θ₀ := by
  rw [ContinuousWithinAt, tendsto_nhds]
  intro W hWopen hm₀W
  have hKdiff : IsCompact (K \ W) := hK.diff hWopen
  have hlt : ∀ m ∈ K \ W, J (mStar θ₀, θ₀) < J (m, θ₀) := by
    intro m hm
    by_contra hnotlt
    push Not at hnotlt
    have hm_min : IsMinOn (fun m' ↦ J (m', θ₀)) K m := fun m' hm' ↦
      hnotlt.trans (hmin θ₀ hθ₀ hm')
    exact hm.2 (huniq θ₀ hθ₀ m hm.1 hm_min ▸ hm₀W)
  have hcover : ∀ m ∈ K \ W, ∃ U : Set E, IsOpen U ∧ m ∈ U ∧
      ∃ B ∈ 𝓝[S] θ₀, ∀ θ ∈ B, ∀ m' ∈ U ∩ K, J (mStar θ₀, θ) < J (m', θ) := by
    intro m hm
    let α : ℝ := (J (mStar θ₀, θ₀) + J (m, θ₀)) / 2
    have hα₁ : J (mStar θ₀, θ₀) < α := by dsimp [α]; linarith [hlt m hm]
    have hα₂ : α < J (m, θ₀) := by dsimp [α]; linarith [hlt m hm]
    have hnhds_prod : {p : E × Θ | α < J p} ∈ 𝓝[K ×ˢ S] (m, θ₀) :=
      hJ (m, θ₀) ⟨hm.1, hθ₀⟩ (isOpen_Ioi.mem_nhds hα₂)
    rw [nhdsWithin_prod_eq] at hnhds_prod
    rcases Filter.mem_prod_iff.mp hnhds_prod with ⟨A, hA, B₁, hB₁, hAB₁⟩
    rcases mem_nhdsWithin.mp hA with ⟨U, hUopen, hmU, hUK⟩
    have hcont_θ : ContinuousWithinAt (fun θ ↦ J (mStar θ₀, θ)) S θ₀ :=
      (hJ (mStar θ₀, θ₀) ⟨hmem θ₀ hθ₀, hθ₀⟩).comp
        (continuousWithinAt_const.prodMk continuousWithinAt_id)
        (fun θ hθ ↦ ⟨hmem θ₀ hθ₀, hθ⟩)
    have hB₂ : {θ : Θ | J (mStar θ₀, θ) < α} ∈ 𝓝[S] θ₀ := hcont_θ (isOpen_Iio.mem_nhds hα₁)
    refine ⟨U, hUopen, hmU, B₁ ∩ {θ : Θ | J (mStar θ₀, θ) < α}, Filter.inter_mem hB₁ hB₂, ?_⟩
    exact fun θ hθ m' hm' ↦ hθ.2.trans (hAB₁ ⟨hUK hm', hθ.1⟩)
  choose U hUopen hmU B hB hUB using hcover
  rcases hKdiff.elim_finite_subcover (fun m : ↥(K \ W) ↦ U m.1 m.2) (fun m ↦ hUopen m.1 m.2)
      (fun m hm ↦ mem_iUnion.mpr ⟨⟨m, hm⟩, hmU m hm⟩) with ⟨F, hF⟩
  have hInter : (⋂ m ∈ F, B m.1 m.2) ∈ 𝓝[S] θ₀ :=
    (Filter.biInter_finset_mem F).mpr fun m _ ↦ hB m.1 m.2
  filter_upwards [self_mem_nhdsWithin, hInter] with θ hθS hθB
  change mStar θ ∈ W
  by_contra hmθW
  rcases mem_iUnion₂.mp (hF ⟨hmem θ hθS, hmθW⟩) with ⟨m, hmF, hmθU⟩
  exact not_le_of_gt (hUB m.1 m.2 θ (mem_iInter₂.mp hθB m hmF) (mStar θ) ⟨hmθU, hmem θ hθS⟩)
    (hmin θ hθS (hmem θ₀ hθ₀))

/-- Continuity on `S` of a unique minimizer selection `mStar : Θ → E` on a compact feasible set
`K ⊆ E`. -/
theorem continuousOn_of_unique_isMinOn_compact
    {J : E × Θ → ℝ} {K : Set E} {S : Set Θ} {mStar : Θ → E}
    (hK : IsCompact K) (hJ : ContinuousOn J (K ×ˢ S))
    (hmem : ∀ θ ∈ S, mStar θ ∈ K)
    (hmin : ∀ θ ∈ S, IsMinOn (fun m ↦ J (m, θ)) K (mStar θ))
    (huniq : ∀ θ ∈ S, ∀ m ∈ K, IsMinOn (fun m' ↦ J (m', θ)) K m → m = mStar θ) :
    ContinuousOn mStar S := fun _ hθ ↦
  continuousWithinAt_of_unique_isMinOn_compact hK hθ hJ hmem hmin huniq

/-- Global continuity of a unique minimizer selection `mStar : Θ → E` on a compact feasible set
`K ⊆ E` when `J : E × Θ → ℝ` is continuous. -/
theorem continuous_of_unique_isMinOn_compact
    {J : E × Θ → ℝ} {K : Set E} {mStar : Θ → E}
    (hK : IsCompact K) (hJ : Continuous J)
    (hmem : ∀ θ, mStar θ ∈ K)
    (hmin : ∀ θ, IsMinOn (fun m ↦ J (m, θ)) K (mStar θ))
    (huniq : ∀ θ, ∀ m ∈ K, IsMinOn (fun m' ↦ J (m', θ)) K m → m = mStar θ) :
    Continuous mStar := by
  rw [← continuousOn_univ]
  exact continuousOn_of_unique_isMinOn_compact hK hJ.continuousOn
    (fun θ _ ↦ hmem θ) (fun θ _ ↦ hmin θ) (fun θ _ ↦ huniq θ)

end BergeUniqueArgmin

/-! ### 2. Banach and Hilbert Parametric Optimality Operators -/

section BanachOperators

variable {E_m E_θ : Type*}
  [NormedAddCommGroup E_m] [NormedSpace ℝ E_m]
  [NormedAddCommGroup E_θ] [NormedSpace ℝ E_θ]

/-- Partial Fréchet derivative of a parametric objective `J : E_m × E_θ → ℝ` with respect to the
state `m` at `(m, θ)`, defined by composing `fderiv ℝ J (m, θ)` with `.inl ℝ E_m E_θ`. -/
@[expose] def paramPartialFDerivM (J : E_m × E_θ → ℝ) (m : E_m) (θ : E_θ) : E_m →L[ℝ] ℝ :=
  (fderiv ℝ J (m, θ)).comp (.inl ℝ E_m E_θ)

theorem paramPartialFDerivM_def (J : E_m × E_θ → ℝ) (m : E_m) (θ : E_θ) :
    paramPartialFDerivM J m θ = (fderiv ℝ J (m, θ)).comp (.inl ℝ E_m E_θ) := rfl

@[simp, grind =]
theorem paramPartialFDerivM_apply (J : E_m × E_θ → ℝ) (m : E_m) (θ : E_θ) (v : E_m) :
    paramPartialFDerivM J m θ v = fderiv ℝ J (m, θ) (v, 0) := rfl

/-- When `J` is Fréchet differentiable at `(m, θ)`, `paramPartialFDerivM J m θ` agrees with the
Fréchet derivative of the slice `m' ↦ J (m', θ)` at `m`. -/
theorem paramPartialFDerivM_eq_fderiv {J : E_m × E_θ → ℝ} {m : E_m} {θ : E_θ}
    (hJ : DifferentiableAt ℝ J (m, θ)) :
    paramPartialFDerivM J m θ = fderiv ℝ (fun m' ↦ J (m', θ)) m :=
  (hJ.hasFDerivAt.comp m (hasFDerivAt_prodMk_left m θ)).fderiv.symm

/-- Partial Hessian operator `∂²_{mm} J(m, θ) : E_m →L[ℝ] (E_m →L[ℝ] ℝ)` of `J` with respect to
`m` at `(m, θ)`. -/
@[expose] def paramHessianM (J : E_m × E_θ → ℝ) (m : E_m) (θ : E_θ) : E_m →L[ℝ] (E_m →L[ℝ] ℝ) :=
  fderiv ℝ (fun m' ↦ paramPartialFDerivM J m' θ) m

theorem paramHessianM_def (J : E_m × E_θ → ℝ) (m : E_m) (θ : E_θ) :
    paramHessianM J m θ = fderiv ℝ (fun m' ↦ paramPartialFDerivM J m' θ) m := rfl

@[simp, grind =]
theorem paramHessianM_apply (J : E_m × E_θ → ℝ) (m : E_m) (θ : E_θ) (v : E_m) :
    paramHessianM J m θ v = fderiv ℝ (fun m' ↦ paramPartialFDerivM J m' θ) m v := rfl

/-- Mixed partial derivative operator `∂²_{θm} J(m, θ) : E_θ →L[ℝ] (E_m →L[ℝ] ℝ)` of `J` at
`(m, θ)`. -/
@[expose] def paramMixedFDeriv (J : E_m × E_θ → ℝ) (m : E_m) (θ : E_θ) : E_θ →L[ℝ] (E_m →L[ℝ] ℝ) :=
  fderiv ℝ (fun θ' ↦ paramPartialFDerivM J m θ') θ

theorem paramMixedFDeriv_def (J : E_m × E_θ → ℝ) (m : E_m) (θ : E_θ) :
    paramMixedFDeriv J m θ = fderiv ℝ (fun θ' ↦ paramPartialFDerivM J m θ') θ := rfl

@[simp, grind =]
theorem paramMixedFDeriv_apply (J : E_m × E_θ → ℝ) (m : E_m) (θ : E_θ) (w : E_θ) :
    paramMixedFDeriv J m θ w = fderiv ℝ (fun θ' ↦ paramPartialFDerivM J m θ') θ w := rfl

/-- Post-optimal sensitivity operator `D(m, θ) = -H(m, θ)⁻¹ ∘ B(m, θ) : E_θ →L[ℝ] E_m` built via
`ContinuousLinearMap.inverse`. -/
@[expose] def postOptimalSensitivity (J : E_m × E_θ → ℝ) (m : E_m) (θ : E_θ) : E_θ →L[ℝ] E_m :=
  -(paramHessianM J m θ).inverse.comp (paramMixedFDeriv J m θ)

theorem postOptimalSensitivity_def (J : E_m × E_θ → ℝ) (m : E_m) (θ : E_θ) :
    postOptimalSensitivity J m θ =
      -(paramHessianM J m θ).inverse.comp (paramMixedFDeriv J m θ) := rfl

@[simp, grind =]
theorem postOptimalSensitivity_apply (J : E_m × E_θ → ℝ) (m : E_m) (θ : E_θ) (w : E_θ) :
    postOptimalSensitivity J m θ w =
      -(paramHessianM J m θ).inverse (paramMixedFDeriv J m θ w) := rfl

end BanachOperators

section HilbertOperators

variable {E_m E_θ : Type*}
  [NormedAddCommGroup E_m] [InnerProductSpace ℝ E_m] [CompleteSpace E_m]
  [NormedAddCommGroup E_θ] [NormedSpace ℝ E_θ]

/-- Partial Riesz gradient `∇_m J(m, θ) : E_m` of `J` with respect to `m` on a complete real inner
product space `E_m`. -/
@[expose] def paramGradM (J : E_m × E_θ → ℝ) (m : E_m) (θ : E_θ) : E_m :=
  (InnerProductSpace.toDual ℝ E_m).symm (paramPartialFDerivM J m θ)

theorem paramGradM_def (J : E_m × E_θ → ℝ) (m : E_m) (θ : E_θ) :
    paramGradM J m θ = (InnerProductSpace.toDual ℝ E_m).symm (paramPartialFDerivM J m θ) := rfl

@[simp, grind =]
theorem inner_paramGradM_left (J : E_m × E_θ → ℝ) (m : E_m) (θ : E_θ) (v : E_m) :
    ⟪paramGradM J m θ, v⟫_ℝ = paramPartialFDerivM J m θ v := by simp [paramGradM]

@[simp]
theorem toDual_paramGradM (J : E_m × E_θ → ℝ) (m : E_m) (θ : E_θ) :
    InnerProductSpace.toDual ℝ E_m (paramGradM J m θ) = paramPartialFDerivM J m θ :=
  (InnerProductSpace.toDual ℝ E_m).apply_symm_apply _

/-- When `J` is Fréchet differentiable at `(m, θ)`, `paramGradM J m θ` coincides with Mathlib's
`gradient` of the slice `m' ↦ J (m', θ)` at `m`. -/
theorem paramGradM_eq_gradient {J : E_m × E_θ → ℝ} {m : E_m} {θ : E_θ}
    (hJ : DifferentiableAt ℝ J (m, θ)) :
    paramGradM J m θ = gradient (fun m' ↦ J (m', θ)) m := by
  rw [paramGradM_def, paramPartialFDerivM_eq_fderiv hJ, gradient]

/-- Hilbert-space partial Hessian self-map `H_op(m, θ) : E_m →L[ℝ] E_m`, defined as the Fréchet
derivative of `m' ↦ paramGradM J m' θ` at `m`. -/
@[expose] def paramHessianOp (J : E_m × E_θ → ℝ) (m : E_m) (θ : E_θ) : E_m →L[ℝ] E_m :=
  fderiv ℝ (fun m' ↦ paramGradM J m' θ) m

theorem paramHessianOp_def (J : E_m × E_θ → ℝ) (m : E_m) (θ : E_θ) :
    paramHessianOp J m θ = fderiv ℝ (fun m' ↦ paramGradM J m' θ) m := rfl

@[simp, grind =]
theorem paramHessianOp_apply (J : E_m × E_θ → ℝ) (m : E_m) (θ : E_θ) (v : E_m) :
    paramHessianOp J m θ v = fderiv ℝ (fun m' ↦ paramGradM J m' θ) m v := rfl

/-- Hilbert-space mixed gradient derivative `B_op(m, θ) : E_θ →L[ℝ] E_m`, defined as the Fréchet
derivative of `θ' ↦ paramGradM J m θ'` at `θ`. -/
@[expose] def paramMixedGradOp (J : E_m × E_θ → ℝ) (m : E_m) (θ : E_θ) : E_θ →L[ℝ] E_m :=
  fderiv ℝ (fun θ' ↦ paramGradM J m θ') θ

theorem paramMixedGradOp_def (J : E_m × E_θ → ℝ) (m : E_m) (θ : E_θ) :
    paramMixedGradOp J m θ = fderiv ℝ (fun θ' ↦ paramGradM J m θ') θ := rfl

@[simp, grind =]
theorem paramMixedGradOp_apply (J : E_m × E_θ → ℝ) (m : E_m) (θ : E_θ) (w : E_θ) :
    paramMixedGradOp J m θ w = fderiv ℝ (fun θ' ↦ paramGradM J m θ') θ w := rfl

/-- The Banach partial Hessian `paramHessianM` factors through the Fréchet–Riesz isomorphism and
the Hilbert Hessian operator `paramHessianOp`. -/
theorem paramHessianM_eq_toDual_comp_paramHessianOp
    (J : E_m × E_θ → ℝ) (m : E_m) (θ : E_θ) :
    paramHessianM J m θ =
      (InnerProductSpace.toDual ℝ E_m).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (paramHessianOp J m θ) := by
  let Φ : E_m ≃L[ℝ] (E_m →L[ℝ] ℝ) := (InnerProductSpace.toDual ℝ E_m).toContinuousLinearEquiv
  have hcomp : (fun m' ↦ paramPartialFDerivM J m' θ) = Φ ∘ (fun m' ↦ paramGradM J m' θ) :=
    funext fun m' ↦ (toDual_paramGradM J m' θ).symm
  rw [paramHessianM_def, hcomp, Φ.comp_fderiv, paramHessianOp_def]

/-- Inner-product representation of `paramHessianM` via `paramHessianOp`. -/
theorem inner_paramHessianOp_left (J : E_m × E_θ → ℝ) (m : E_m) (θ : E_θ) (v w : E_m) :
    ⟪paramHessianOp J m θ v, w⟫_ℝ = paramHessianM J m θ v w := by
  rw [paramHessianM_eq_toDual_comp_paramHessianOp]; rfl

/-- The mixed partial derivative `paramMixedFDeriv` factors through the Fréchet–Riesz isomorphism
and `paramMixedGradOp`. -/
theorem paramMixedFDeriv_eq_toDual_comp_paramMixedGradOp
    (J : E_m × E_θ → ℝ) (m : E_m) (θ : E_θ) :
    paramMixedFDeriv J m θ =
      (InnerProductSpace.toDual ℝ E_m).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (paramMixedGradOp J m θ) := by
  let Φ : E_m ≃L[ℝ] (E_m →L[ℝ] ℝ) := (InnerProductSpace.toDual ℝ E_m).toContinuousLinearEquiv
  have hcomp : (fun θ' ↦ paramPartialFDerivM J m θ') = Φ ∘ (fun θ' ↦ paramGradM J m θ') :=
    funext fun θ' ↦ (toDual_paramGradM J m θ').symm
  rw [paramMixedFDeriv_def, hcomp, Φ.comp_fderiv, paramMixedGradOp_def]

/-- Equivalence between invertibility of `paramHessianOp` and invertibility of `paramHessianM`. -/
@[simp, grind =]
theorem isInvertible_paramHessianOp_iff (J : E_m × E_θ → ℝ) (m : E_m) (θ : E_θ) :
    (paramHessianOp J m θ).IsInvertible ↔ (paramHessianM J m θ).IsInvertible := by
  let Φ : E_m ≃L[ℝ] (E_m →L[ℝ] ℝ) := (InnerProductSpace.toDual ℝ E_m).toContinuousLinearEquiv
  have heq : paramHessianM J m θ = (Φ : E_m →L[ℝ] (E_m →L[ℝ] ℝ)).comp (paramHessianOp J m θ) :=
    paramHessianM_eq_toDual_comp_paramHessianOp J m θ
  rw [heq, ContinuousLinearMap.isInvertible_equiv_comp]

/-- Hilbert-space representation of the post-optimal sensitivity operator:
`postOptimalSensitivity J m θ = -(paramHessianOp J m θ).inverse ∘L paramMixedGradOp J m θ`. -/
theorem postOptimalSensitivity_eq_neg_hessianOp_inverse_comp
    (J : E_m × E_θ → ℝ) (m : E_m) (θ : E_θ) :
    postOptimalSensitivity J m θ =
      -(paramHessianOp J m θ).inverse.comp (paramMixedGradOp J m θ) := by
  let Φ : E_m ≃L[ℝ] (E_m →L[ℝ] ℝ) := (InnerProductSpace.toDual ℝ E_m).toContinuousLinearEquiv
  have hH : paramHessianM J m θ = (Φ : E_m →L[ℝ] (E_m →L[ℝ] ℝ)).comp (paramHessianOp J m θ) :=
    paramHessianM_eq_toDual_comp_paramHessianOp J m θ
  have hB : paramMixedFDeriv J m θ =
      (Φ : E_m →L[ℝ] (E_m →L[ℝ] ℝ)).comp (paramMixedGradOp J m θ) :=
    paramMixedFDeriv_eq_toDual_comp_paramMixedGradOp J m θ
  rw [postOptimalSensitivity_def, hH, hB, ContinuousLinearMap.inverse_equiv_comp]
  ext w; simp [Φ]

/-- Lax–Milgram coercivity criterion for continuous invertibility of `paramHessianOp` on any
complete real inner product space `E_m`. -/
theorem isInvertible_paramHessianOp_of_coercive {J : E_m × E_θ → ℝ} {m : E_m} {θ : E_θ}
    (hcoerc : ∃ c > 0, ∀ v : E_m, c * ‖v‖ ^ 2 ≤ ⟪paramHessianOp J m θ v, v⟫_ℝ) :
    (paramHessianOp J m θ).IsInvertible := by
  rcases hcoerc with ⟨c, hc, hle⟩
  have hB : IsCoercive (paramHessianM J m θ) :=
    ⟨c, hc, fun v ↦ by rw [← inner_paramHessianOp_left, mul_assoc, ← sq]; exact hle v⟩
  refine ⟨hB.continuousLinearEquivOfBilin, ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ
    fun w ↦ ?_⟩
  rw [ContinuousLinearEquiv.coe_coe, hB.continuousLinearEquivOfBilin_apply,
    inner_paramHessianOp_left]

/-- Lax–Milgram coercivity criterion for continuous invertibility of `paramHessianM` on any
complete real inner product space `E_m`. -/
theorem isInvertible_paramHessianM_of_coercive {J : E_m × E_θ → ℝ} {m : E_m} {θ : E_θ}
    (hcoerc : ∃ c > 0, ∀ v : E_m, c * ‖v‖ ^ 2 ≤ ⟪paramHessianOp J m θ v, v⟫_ℝ) :
    (paramHessianM J m θ).IsInvertible :=
  (isInvertible_paramHessianOp_iff J m θ).mp (isInvertible_paramHessianOp_of_coercive hcoerc)

/-- Finite-dimensional strict positive-definiteness criterion for invertibility of
`paramHessianOp`. -/
theorem isInvertible_paramHessianOp_of_pos_inner [FiniteDimensional ℝ E_m]
    {J : E_m × E_θ → ℝ} {m : E_m} {θ : E_θ}
    (hpos : ∀ v : E_m, v ≠ 0 → 0 < ⟪paramHessianOp J m θ v, v⟫_ℝ) :
    (paramHessianOp J m θ).IsInvertible := by
  let L : E_m →ₗ[ℝ] E_m := (paramHessianOp J m θ).toLinearMap
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    have hposv := hpos v hv0
    have hzero : paramHessianOp J m θ v = 0 := LinearMap.mem_ker.mp hv
    rw [hzero, inner_zero_left] at hposv
    exact lt_irrefl 0 hposv
  let eL : E_m ≃ₗ[ℝ] E_m :=
    LinearEquiv.ofBijective L ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact ⟨eL.toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ ↦ rfl⟩

/-- Finite-dimensional strict positive-definiteness criterion for invertibility of
`paramHessianM`. -/
theorem isInvertible_paramHessianM_of_pos_inner [FiniteDimensional ℝ E_m]
    {J : E_m × E_θ → ℝ} {m : E_m} {θ : E_θ}
    (hpos : ∀ v : E_m, v ≠ 0 → 0 < ⟪paramHessianOp J m θ v, v⟫_ℝ) :
    (paramHessianM J m θ).IsInvertible :=
  (isInvertible_paramHessianOp_iff J m θ).mp (isInvertible_paramHessianOp_of_pos_inner hpos)

end HilbertOperators

/-! ### 3. Fiacco–Bonnans–Shapiro Smooth Post-Optimal Sensitivity via IFT -/

section Stationarity

variable {E_m E_θ : Type*}
  [NormedAddCommGroup E_m] [NormedSpace ℝ E_m]
  [NormedAddCommGroup E_θ] [NormedSpace ℝ E_θ]

/-- First-order Fermat stationarity of `paramPartialFDerivM` at a local minimizer in `m` when `J`
is Fréchet differentiable at `(m, θ)`. -/
theorem paramPartialFDerivM_eq_zero_of_isLocalMin {J : E_m × E_θ → ℝ} {m : E_m} {θ : E_θ}
    (hJ : DifferentiableAt ℝ J (m, θ)) (hmin : IsLocalMin (fun m' ↦ J (m', θ)) m) :
    paramPartialFDerivM J m θ = 0 := by
  rw [paramPartialFDerivM_eq_fderiv hJ]
  exact hmin.fderiv_eq_zero

/-- First-order Fermat stationarity of `paramPartialFDerivM` at a minimizer on an open set
`U₀ ⊆ E_m` when `J` is Fréchet differentiable at `(m, θ)`. -/
theorem paramPartialFDerivM_eq_zero_of_isMinOn_isOpen
    {J : E_m × E_θ → ℝ} {U₀ : Set E_m} {m : E_m} {θ : E_θ}
    (hU₀ : IsOpen U₀) (hm : m ∈ U₀) (hJ : DifferentiableAt ℝ J (m, θ))
    (hmin : IsMinOn (fun m' ↦ J (m', θ)) U₀ m) :
    paramPartialFDerivM J m θ = 0 :=
  paramPartialFDerivM_eq_zero_of_isLocalMin hJ (hmin.isLocalMin (hU₀.mem_nhds hm))

end Stationarity

section ImplicitSensitivity

variable {E_m E_θ : Type*}
  [NormedAddCommGroup E_m] [NormedSpace ℝ E_m] [CompleteSpace E_m]
  [NormedAddCommGroup E_θ] [NormedSpace ℝ E_θ] [CompleteSpace E_θ]

/-- Local `C^n` implicit extension and post-optimal sensitivity formula around `θ₀ ∈ S` for a
continuous-within-`S` stationary map `mStar : E_θ → E_m` of a `C^{n+1}` functional `J` (`n ≠ 0`)
whose partial Hessian `paramHessianM J (mStar θ₀) θ₀` is continuously invertible. -/
theorem exists_isOpen_contDiffOn_eq_of_stationary_continuousWithinAt
    {J : E_m × E_θ → ℝ} {Ω : Set (E_m × E_θ)} {S : Set E_θ} {mStar : E_θ → E_m}
    {θ₀ : E_θ} {n : ℕ∞ω}
    (hΩ : IsOpen Ω) (hJ : ContDiffOn ℝ (n + 1) J Ω) (hn : n ≠ 0) (hmemΩ : (mStar θ₀, θ₀) ∈ Ω)
    (hH : (paramHessianM J (mStar θ₀) θ₀).IsInvertible) (hθ₀ : θ₀ ∈ S)
    (hcont : ContinuousWithinAt mStar S θ₀)
    (hstat : ∀ᶠ θ in 𝓝[S] θ₀, paramPartialFDerivM J (mStar θ) θ = 0) :
    ∃ V : Set E_θ, IsOpen V ∧ θ₀ ∈ V ∧
      ∃ ψ : E_θ → E_m, ContDiffOn ℝ n ψ V ∧ ψ θ₀ = mStar θ₀ ∧
        HasStrictFDerivAt ψ (postOptimalSensitivity J (mStar θ₀) θ₀) θ₀ ∧
        ∀ᶠ θ in 𝓝[S] θ₀, mStar θ = ψ θ := by
  let swap : E_θ × E_m →L[ℝ] E_m × E_θ :=
    (ContinuousLinearMap.snd ℝ E_θ E_m).prod (ContinuousLinearMap.fst ℝ E_θ E_m)
  let Ω' : Set (E_θ × E_m) := swap ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage swap.continuous
  let u₀ : E_θ × E_m := (θ₀, mStar θ₀)
  have hu₀ : u₀ ∈ Ω' := hmemΩ
  let F : E_θ × E_m → (E_m →L[ℝ] ℝ) := fun p ↦ paramPartialFDerivM J p.2 p.1
  let postL : (E_m × E_θ →L[ℝ] ℝ) →L[ℝ] (E_m →L[ℝ] ℝ) :=
    (ContinuousLinearMap.inl ℝ E_m E_θ).precomp ℝ
  have hF_cd : ContDiffOn ℝ n F Ω' :=
    postL.contDiff.comp_contDiffOn
      ((hJ.fderiv_of_isOpen hΩ le_rfl).comp swap.contDiff.contDiffOn fun _ hp ↦ hp)
  have hF_at : ContDiffAt ℝ n F u₀ := hF_cd.contDiffAt (hΩ'.mem_nhds hu₀)
  have hF_diff : DifferentiableAt ℝ F u₀ := hF_at.differentiableAt hn
  have hF_inr : fderiv ℝ F u₀ ∘L ContinuousLinearMap.inr ℝ E_θ E_m =
      paramHessianM J (mStar θ₀) θ₀ :=
    (hF_diff.hasFDerivAt.comp (mStar θ₀) (hasFDerivAt_prodMk_right θ₀ (mStar θ₀))).fderiv.symm
  have hF_inl : fderiv ℝ F u₀ ∘L ContinuousLinearMap.inl ℝ E_θ E_m =
      paramMixedFDeriv J (mStar θ₀) θ₀ := by
    have h1 : HasFDerivAt F (fderiv ℝ F u₀) (θ₀, mStar θ₀) := hF_diff.hasFDerivAt
    have h2 : HasFDerivAt (fun θ : E_θ ↦ (θ, mStar θ₀))
        (ContinuousLinearMap.inl ℝ E_θ E_m) θ₀ := hasFDerivAt_prodMk_left θ₀ (mStar θ₀)
    exact (h1.comp θ₀ h2).fderiv.symm
  have hi : (fderiv ℝ F u₀ ∘L ContinuousLinearMap.inr ℝ E_θ E_m).IsInvertible := hF_inr ▸ hH
  rcases hF_cd.exists_isOpen_contDiffOn_implicitFunction hΩ' hu₀ hn hi with ⟨V, hVopen, hθ₀V, hψV⟩
  let ψ : E_θ → E_m := hF_at.implicitFunction hn hi
  have hψ_strict : HasStrictFDerivAt ψ (postOptimalSensitivity J (mStar θ₀) θ₀) θ₀ := by
    have hs := hF_at.hasStrictFDerivAt_implicitFunction hn hi
    rwa [hF_inr, hF_inl, ← postOptimalSensitivity_def] at hs
  have hFu₀ : F u₀ = 0 := by
    rcases mem_nhdsWithin.mp hstat with ⟨U, _, hθ₀U, hUS⟩
    exact hUS ⟨hθ₀U, hθ₀⟩
  have hev_graph : ∀ᶠ θ in 𝓝[S] θ₀, F (θ, mStar θ) = F u₀ ↔ ψ θ = mStar θ :=
    (continuousWithinAt_id.prodMk hcont).eventually (hF_at.eventually_apply_eq_iff_implicitFunction
      hn hi)
  have hev_eq : ∀ᶠ θ in 𝓝[S] θ₀, mStar θ = ψ θ := by
    filter_upwards [hstat, hev_graph] with θ hθ_zero hθ_iff
    exact (hθ_iff.mp (hθ_zero.trans hFu₀.symm)).symm
  exact ⟨V, hVopen, hθ₀V, ψ, hψV, hF_at.implicitFunction_apply_self hn hi, hψ_strict, hev_eq⟩

/-- Relative Fréchet differentiability of `mStar` within `S` at `θ₀` with derivative
`postOptimalSensitivity J (mStar θ₀) θ₀`. -/
theorem hasFDerivWithinAt_postOptimalSensitivity
    {J : E_m × E_θ → ℝ} {Ω : Set (E_m × E_θ)} {S : Set E_θ} {mStar : E_θ → E_m}
    {θ₀ : E_θ} {n : ℕ∞ω}
    (hΩ : IsOpen Ω) (hJ : ContDiffOn ℝ (n + 1) J Ω) (hn : n ≠ 0) (hmemΩ : (mStar θ₀, θ₀) ∈ Ω)
    (hH : (paramHessianM J (mStar θ₀) θ₀).IsInvertible) (hθ₀ : θ₀ ∈ S)
    (hcont : ContinuousWithinAt mStar S θ₀)
    (hstat : ∀ᶠ θ in 𝓝[S] θ₀, paramPartialFDerivM J (mStar θ) θ = 0) :
    HasFDerivWithinAt mStar (postOptimalSensitivity J (mStar θ₀) θ₀) S θ₀ := by
  rcases exists_isOpen_contDiffOn_eq_of_stationary_continuousWithinAt
      hΩ hJ hn hmemΩ hH hθ₀ hcont hstat with ⟨_, _, _, ψ, _, hψ₀, hψ_strict, hev_eq⟩
  exact (hψ_strict.hasFDerivAt.hasFDerivWithinAt (s := S)).congr_of_eventuallyEq hev_eq hψ₀.symm

/-- Strict Fréchet differentiability of `mStar` at an interior parameter `θ₀` (`S ∈ 𝓝 θ₀`) with
strict derivative `postOptimalSensitivity J (mStar θ₀) θ₀`. -/
theorem hasStrictFDerivAt_postOptimalSensitivity
    {J : E_m × E_θ → ℝ} {Ω : Set (E_m × E_θ)} {S : Set E_θ} {mStar : E_θ → E_m}
    {θ₀ : E_θ} {n : ℕ∞ω}
    (hΩ : IsOpen Ω) (hJ : ContDiffOn ℝ (n + 1) J Ω) (hn : n ≠ 0) (hmemΩ : (mStar θ₀, θ₀) ∈ Ω)
    (hH : (paramHessianM J (mStar θ₀) θ₀).IsInvertible) (hS : S ∈ 𝓝 θ₀)
    (hcont : ContinuousWithinAt mStar S θ₀)
    (hstat : ∀ᶠ θ in 𝓝[S] θ₀, paramPartialFDerivM J (mStar θ) θ = 0) :
    HasStrictFDerivAt mStar (postOptimalSensitivity J (mStar θ₀) θ₀) θ₀ := by
  rcases exists_isOpen_contDiffOn_eq_of_stationary_continuousWithinAt
      hΩ hJ hn hmemΩ hH (mem_of_mem_nhds hS) hcont hstat with ⟨_, _, _, ψ, _, _, hψ_strict, hev_eq⟩
  rw [nhdsWithin_eq_nhds.mpr hS] at hev_eq
  exact hψ_strict.congr_of_eventuallyEq (EventuallyEq.symm hev_eq)

/-- `C^n` regularity within `S` at `θ₀` of a continuous-within-`S` stationary map `mStar` with
invertible partial Hessian. -/
theorem contDiffWithinAt_of_stationary_continuousWithinAt
    {J : E_m × E_θ → ℝ} {Ω : Set (E_m × E_θ)} {S : Set E_θ} {mStar : E_θ → E_m}
    {θ₀ : E_θ} {n : ℕ∞ω}
    (hΩ : IsOpen Ω) (hJ : ContDiffOn ℝ (n + 1) J Ω) (hn : n ≠ 0) (hmemΩ : (mStar θ₀, θ₀) ∈ Ω)
    (hH : (paramHessianM J (mStar θ₀) θ₀).IsInvertible) (hθ₀ : θ₀ ∈ S)
    (hcont : ContinuousWithinAt mStar S θ₀)
    (hstat : ∀ᶠ θ in 𝓝[S] θ₀, paramPartialFDerivM J (mStar θ) θ = 0) :
    ContDiffWithinAt ℝ n mStar S θ₀ := by
  rcases exists_isOpen_contDiffOn_eq_of_stationary_continuousWithinAt
      hΩ hJ hn hmemΩ hH hθ₀ hcont hstat with ⟨V, hVopen, hθ₀V, ψ, hψV, hψ₀, _, hev_eq⟩
  exact (hψV.contDiffAt (hVopen.mem_nhds hθ₀V)).contDiffWithinAt.congr_of_eventuallyEq
    hev_eq hψ₀.symm

/-- Combined Berge compact-uniqueness and Fiacco–Bonnans–Shapiro smooth post-optimal sensitivity
theorem: if `mStar θ` is the unique minimizer of `J (·, θ)` on compact `K`, lies in an open subset
`U₀ ⊆ K` with `(mStar θ, θ) ∈ Ω`, and has invertible partial Hessian for every `θ ∈ S`, then
`mStar` is `C^n` on `S` with relative Fréchet derivative `postOptimalSensitivity J (mStar θ) θ`
at every `θ ∈ S`. -/
theorem contDiffOn_of_unique_isMinOn_compact
    {J : E_m × E_θ → ℝ} {K U₀ : Set E_m} {S : Set E_θ} {Ω : Set (E_m × E_θ)}
    {mStar : E_θ → E_m} {n : ℕ∞ω}
    (hK : IsCompact K) (hU₀open : IsOpen U₀) (hU₀sub : U₀ ⊆ K)
    (hΩ : IsOpen Ω) (hJcont : ContinuousOn J (K ×ˢ S))
    (hJdiff : ContDiffOn ℝ (n + 1) J Ω) (hn : n ≠ 0)
    (hmemU₀ : ∀ θ ∈ S, mStar θ ∈ U₀)
    (hmemΩ : ∀ θ ∈ S, (mStar θ, θ) ∈ Ω)
    (hmin : ∀ θ ∈ S, IsMinOn (fun m ↦ J (m, θ)) K (mStar θ))
    (huniq : ∀ θ ∈ S, ∀ m ∈ K, IsMinOn (fun m' ↦ J (m', θ)) K m → m = mStar θ)
    (hH : ∀ θ ∈ S, (paramHessianM J (mStar θ) θ).IsInvertible) :
    ContDiffOn ℝ n mStar S ∧
      ∀ θ ∈ S, HasFDerivWithinAt mStar (postOptimalSensitivity J (mStar θ) θ) S θ := by
  have hmemK : ∀ θ ∈ S, mStar θ ∈ K := fun θ hθ ↦ hU₀sub (hmemU₀ θ hθ)
  have hcontOn : ContinuousOn mStar S :=
    continuousOn_of_unique_isMinOn_compact hK hJcont hmemK hmin huniq
  have hstatAll : ∀ θ ∈ S, paramPartialFDerivM J (mStar θ) θ = 0 := by
    intro θ hθ
    have h1le : (1 : ℕ∞ω) ≤ n + 1 := by simp
    have hJd : DifferentiableAt ℝ J (mStar θ, θ) :=
      ((hJdiff.contDiffAt (hΩ.mem_nhds (hmemΩ θ hθ))).of_le h1le).differentiableAt one_ne_zero
    have hminU₀ : IsMinOn (fun m ↦ J (m, θ)) U₀ (mStar θ) := (hmin θ hθ).of_subset hU₀sub
    exact paramPartialFDerivM_eq_zero_of_isMinOn_isOpen hU₀open (hmemU₀ θ hθ) hJd hminU₀
  have hev_stat : ∀ θ₀ ∈ S, ∀ᶠ θ in 𝓝[S] θ₀, paramPartialFDerivM J (mStar θ) θ = 0 := by
    intro θ₀ _
    filter_upwards [self_mem_nhdsWithin] with θ hθ using hstatAll θ hθ
  refine ⟨fun θ₀ hθ₀ ↦ contDiffWithinAt_of_stationary_continuousWithinAt
      hΩ hJdiff hn (hmemΩ θ₀ hθ₀) (hH θ₀ hθ₀) hθ₀ (hcontOn θ₀ hθ₀) (hev_stat θ₀ hθ₀),
    fun θ₀ hθ₀ ↦ hasFDerivWithinAt_postOptimalSensitivity
      hΩ hJdiff hn (hmemΩ θ₀ hθ₀) (hH θ₀ hθ₀) hθ₀ (hcontOn θ₀ hθ₀) (hev_stat θ₀ hθ₀)⟩

end ImplicitSensitivity

/-! ### 4. Affine Parameter-Segment Homotopy IVP and Tube Uniqueness -/

section AffineSegmentIVP

variable {E_m E_θ : Type*}
  [NormedAddCommGroup E_m] [NormedSpace ℝ E_m]
  [NormedAddCommGroup E_θ] [NormedSpace ℝ E_θ]

/-- Affine parameter segment `t ↦ θ₀ + t • (θ₁ - θ₀)` connecting `θ₀` at `t = 0` to `θ₁` at
`t = 1`. -/
@[expose]
def affineSegment (θ₀ θ₁ : E_θ) (t : ℝ) : E_θ :=
  θ₀ + t • (θ₁ - θ₀)

theorem affineSegment_def (θ₀ θ₁ : E_θ) (t : ℝ) :
    affineSegment θ₀ θ₁ t = θ₀ + t • (θ₁ - θ₀) := rfl

@[simp, grind =]
theorem affineSegment_zero (θ₀ θ₁ : E_θ) : affineSegment θ₀ θ₁ 0 = θ₀ := by simp [affineSegment]

@[simp, grind =]
theorem affineSegment_one (θ₀ θ₁ : E_θ) : affineSegment θ₀ θ₁ 1 = θ₁ := by simp [affineSegment]

/-- Time derivative of `affineSegment θ₀ θ₁` at any `t : ℝ`. -/
theorem hasDerivAt_affineSegment (θ₀ θ₁ : E_θ) (t : ℝ) :
    HasDerivAt (affineSegment θ₀ θ₁) (θ₁ - θ₀) t := by
  have h : HasDerivAt (fun s : ℝ ↦ θ₀ + s • (θ₁ - θ₀)) ((1 : ℝ) • (θ₁ - θ₀)) t :=
    ((hasDerivAt_id t).smul_const (θ₁ - θ₀)).const_add θ₀
  rwa [one_smul] at h

/-- For a convex set `S ⊆ E_θ` containing `θ₀` and `θ₁`, `affineSegment θ₀ θ₁ t ∈ S` for every
`t ∈ Set.Icc 0 1`. -/
theorem affineSegment_mem_of_convex {S : Set E_θ} {θ₀ θ₁ : E_θ} {t : ℝ}
    (hS : Convex ℝ S) (hθ₀ : θ₀ ∈ S) (hθ₁ : θ₁ ∈ S) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    affineSegment θ₀ θ₁ t ∈ S := by
  have heq : θ₀ + t • (θ₁ - θ₀) = (1 - t) • θ₀ + t • θ₁ := by
    rw [sub_smul, smul_sub, one_smul]; abel
  rw [affineSegment_def, heq]
  exact hS hθ₀ hθ₁ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- Sensitivity homotopy vector field along `affineSegment θ₀ θ₁`:
`V(t, m) = postOptimalSensitivity J m (affineSegment θ₀ θ₁ t) (θ₁ - θ₀)`. -/
@[expose]
def sensitivityHomotopyField (J : E_m × E_θ → ℝ) (θ₀ θ₁ : E_θ) (t : ℝ) (m : E_m) : E_m :=
  postOptimalSensitivity J m (affineSegment θ₀ θ₁ t) (θ₁ - θ₀)

theorem sensitivityHomotopyField_def (J : E_m × E_θ → ℝ) (θ₀ θ₁ : E_θ) (t : ℝ) (m : E_m) :
    sensitivityHomotopyField J θ₀ θ₁ t m =
      postOptimalSensitivity J m (affineSegment θ₀ θ₁ t) (θ₁ - θ₀) := rfl

@[simp, grind =]
theorem sensitivityHomotopyField_apply (J : E_m × E_θ → ℝ) (θ₀ θ₁ : E_θ) (t : ℝ) (m : E_m) :
    sensitivityHomotopyField J θ₀ θ₁ t m =
      -(paramHessianM J m (affineSegment θ₀ θ₁ t)).inverse
        (paramMixedFDeriv J m (affineSegment θ₀ θ₁ t) (θ₁ - θ₀)) := rfl

/-- Chain-rule initial value problem along `affineSegment θ₀ θ₁`: if the segment maps `[0, 1]`
into `S` and `mStar` has relative Fréchet derivative `postOptimalSensitivity J (mStar θ) θ` within
`S` at every `θ ∈ S`, then `y t = mStar (affineSegment θ₀ θ₁ t)` satisfies boundary values
`y 0 = mStar θ₀`, `y 1 = mStar θ₁`, and the relative ODE
`HasDerivWithinAt y (sensitivityHomotopyField J θ₀ θ₁ t (y t)) (Set.Icc 0 1) t` on `[0, 1]`. -/
theorem hasDerivWithinAt_comp_affineSegment
    {J : E_m × E_θ → ℝ} {S : Set E_θ} {mStar : E_θ → E_m} {θ₀ θ₁ : E_θ}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, affineSegment θ₀ θ₁ t ∈ S)
    (hsens : ∀ θ ∈ S, HasFDerivWithinAt mStar (postOptimalSensitivity J (mStar θ) θ) S θ) :
    mStar (affineSegment θ₀ θ₁ 0) = mStar θ₀ ∧
      mStar (affineSegment θ₀ θ₁ 1) = mStar θ₁ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s ↦ mStar (affineSegment θ₀ θ₁ s))
          (sensitivityHomotopyField J θ₀ θ₁ t (mStar (affineSegment θ₀ θ₁ t)))
          (Set.Icc 0 1) t :=
  ⟨by simp, by simp, fun t ht ↦
    (hsens (affineSegment θ₀ θ₁ t) (hseg t ht)).comp_hasDerivWithinAt t
      (hasDerivAt_affineSegment θ₀ θ₁ t).hasDerivWithinAt hseg⟩

/-- Tube-localized Grönwall trajectory uniqueness on `[0, 1]` for the sensitivity homotopy initial
value problem when `sensitivityHomotopyField J θ₀ θ₁ t` is `L`-Lipschitz on a tube `tube t`. -/
theorem eqOn_Icc_of_sensitivity_ivp_tube
    {J : E_m × E_θ → ℝ} {θ₀ θ₁ : E_θ} {tube : ℝ → Set E_m} {L : NNReal} {y₁ y₂ : ℝ → E_m}
    (hlip : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      LipschitzOnWith L (sensitivityHomotopyField J θ₀ θ₁ t) (tube t))
    (hy₁_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, y₁ t ∈ tube t)
    (hy₂_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, y₂ t ∈ tube t)
    (hy₁_ode : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt y₁ (sensitivityHomotopyField J θ₀ θ₁ t (y₁ t)) (Set.Icc 0 1) t)
    (hy₂_ode : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt y₂ (sensitivityHomotopyField J θ₀ θ₁ t (y₂ t)) (Set.Icc 0 1) t)
    (hinit : y₁ 0 = y₂ 0) :
    Set.EqOn y₁ y₂ (Set.Icc 0 1) := by
  have hright : ∀ {y : ℝ → E_m} {d : E_m} {t : ℝ}, t ∈ Set.Ico (0 : ℝ) 1 →
      HasDerivWithinAt y d (Set.Icc 0 1) t → HasDerivWithinAt y d (Set.Ici t) t := by
    intro y d t ht hd
    have hd' : HasDerivWithinAt y d (Set.Ico t 1) t :=
      hd.mono fun s hs ↦ ⟨ht.1.trans hs.1, hs.2.le⟩
    have hnhds : 𝓝[Set.Ico t 1] t = 𝓝[Set.Ici t] t := by
      have heq : Set.Ico t 1 = Set.Iio 1 ∩ Set.Ici t :=
        Set.ext fun _ ↦ ⟨fun hs ↦ ⟨hs.2, hs.1⟩, fun hs ↦ ⟨hs.2, hs.1⟩⟩
      rw [heq, nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht.2))]
    rwa [HasDerivWithinAt, HasDerivAtFilter, ← hnhds]
  have hdist := dist_le_of_trajectories_ODE_of_mem
    (v := sensitivityHomotopyField J θ₀ θ₁) (s := tube) (K := L) (a := 0) (b := 1) (δ := 0)
    (fun t ht ↦ hlip t ⟨ht.1, ht.2.le⟩) (fun t ht ↦ (hy₁_ode t ht).continuousWithinAt)
    (fun t ht ↦ hright ht (hy₁_ode t ⟨ht.1, ht.2.le⟩)) (fun t ht ↦ hy₁_mem t ⟨ht.1, ht.2.le⟩)
    (fun t ht ↦ (hy₂_ode t ht).continuousWithinAt)
    (fun t ht ↦ hright ht (hy₂_ode t ⟨ht.1, ht.2.le⟩)) (fun t ht ↦ hy₂_mem t ⟨ht.1, ht.2.le⟩)
    (by simp [hinit])
  exact fun t ht ↦ dist_le_zero.mp (by simpa using hdist t ht)

end AffineSegmentIVP

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `ℝ × ℝ` -/

section Witnesses

private lemma real_paramPartialFDerivM_eq_deriv {J : ℝ × ℝ → ℝ} {m θ : ℝ}
    (hJ : DifferentiableAt ℝ J (m, θ)) :
    paramPartialFDerivM J m θ =
      (deriv (fun m' ↦ J (m', θ)) m) • ContinuousLinearMap.id ℝ ℝ := by
  rw [paramPartialFDerivM_eq_fderiv hJ, ← toSpanSingleton_deriv]
  exact ContinuousLinearMap.ext fun v ↦ by simp [mul_comm]

private lemma real_smulRight_id_comp :
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)).comp
      (ContinuousLinearMap.apply ℝ ℝ 1) = .id ℝ (ℝ →L[ℝ] ℝ) := by
  refine ContinuousLinearMap.ext fun φ ↦ ContinuousLinearMap.ext fun v ↦ ?_
  have hv : φ v = v * φ 1 := by simpa [smul_eq_mul] using φ.map_smul v (1 : ℝ)
  simp [hv, mul_comm]

private lemma real_smulRight_id_isInvertible :
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)).IsInvertible :=
  .of_inverse real_smulRight_id_comp (ContinuousLinearMap.ext fun v ↦ by simp)

private lemma real_smulRight_id_inverse :
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)).inverse =
      ContinuousLinearMap.apply ℝ ℝ 1 :=
  ContinuousLinearMap.inverse_eq real_smulRight_id_comp (ContinuousLinearMap.ext fun v ↦ by simp)

private lemma real_fderiv_smul_id {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    fderiv ℝ (fun y : ℝ ↦ g y • ContinuousLinearMap.id ℝ ℝ) x =
      g' • ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)) := by
  rw [(hg.hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ ℝ)).fderiv]
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; ring

/-- Non-vacuity witness on `ℝ × ℝ`: for `J(m, θ) = m^2 / 2 - θ * m` on `K = [-2, 2]`,
`U₀ = (-2, 2)`, and `S = [-1, 1]`, every hypothesis of `contDiffOn_of_unique_isMinOn_compact` is
jointly satisfied by `mStar θ = θ`, with `postOptimalSensitivity J θ θ 1 = 1`. -/
private theorem exists_quadratic_postOptimalSensitivity_witness :
    ∃ (J : ℝ × ℝ → ℝ) (K U₀ S : Set ℝ) (mStar : ℝ → ℝ),
      IsCompact K ∧ IsOpen U₀ ∧ U₀ ⊆ K ∧ S.Nonempty ∧ ContDiff ℝ ∞ J ∧
      (∀ θ ∈ S, mStar θ ∈ U₀) ∧ (∀ θ ∈ S, IsMinOn (fun m ↦ J (m, θ)) K (mStar θ)) ∧
      (∀ θ ∈ S, ∀ m ∈ K, IsMinOn (fun m' ↦ J (m', θ)) K m → m = mStar θ) ∧
      (∀ θ ∈ S, (paramHessianM J (mStar θ) θ).IsInvertible) ∧ ContDiffOn ℝ ∞ mStar S ∧
      (∀ θ ∈ S, HasFDerivWithinAt mStar (postOptimalSensitivity J (mStar θ) θ) S θ) ∧
      (∀ θ ∈ S, postOptimalSensitivity J (mStar θ) θ 1 = 1) := by
  let J : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 / 2 - p.2 * p.1
  let K : Set ℝ := Set.Icc (-2) 2
  let U₀ : Set ℝ := Set.Ioo (-2) 2
  let S : Set ℝ := Set.Icc (-1) 1
  have hJcd : ContDiff ℝ ∞ J := by
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.1 ^ 2 / 2 - p.2 * p.1); fun_prop
  have hpart : ∀ m θ : ℝ, paramPartialFDerivM J m θ =
      (m - θ) • ContinuousLinearMap.id ℝ ℝ := fun m θ ↦ by
    rw [real_paramPartialFDerivM_eq_deriv (hJcd.differentiable (by simp) (m, θ))]
    have h1 : HasDerivAt (fun m' : ℝ ↦ m' ^ 2 / 2) m m := by
      simpa using ((hasDerivAt_pow 2 m).div_const 2)
    have h2 : HasDerivAt (fun m' : ℝ ↦ θ * m') θ m := by simpa using (hasDerivAt_id m).const_mul θ
    rw [(h1.fun_sub h2).deriv]
  have hHess : ∀ m θ : ℝ, paramHessianM J m θ =
      (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ) := fun m θ ↦ by
    rw [paramHessianM_def, show (fun m' ↦ paramPartialFDerivM J m' θ) =
        fun m' : ℝ ↦ (m' - θ) • ContinuousLinearMap.id ℝ ℝ from funext fun m' ↦ hpart m' θ,
      real_fderiv_smul_id ((hasDerivAt_id' m).sub_const θ), one_smul]
  have hMix : ∀ m θ : ℝ, paramMixedFDeriv J m θ =
      -(ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ) := fun m θ ↦ by
    have hd : HasDerivAt (fun θ' : ℝ ↦ m - θ') (-1) θ := by
      simpa using (hasDerivAt_const θ m).fun_sub (hasDerivAt_id' θ)
    rw [paramMixedFDeriv_def, show (fun θ' ↦ paramPartialFDerivM J m θ') =
        fun θ' : ℝ ↦ (m - θ') • ContinuousLinearMap.id ℝ ℝ from funext fun θ' ↦ hpart m θ',
      real_fderiv_smul_id hd]
    exact ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp
  have hHinv : ∀ m θ : ℝ, (paramHessianM J m θ).IsInvertible := fun m θ ↦ by
    rw [hHess]; exact real_smulRight_id_isInvertible
  have hmemU₀ : ∀ θ ∈ S, id θ ∈ U₀ := fun θ hθ ↦ by
    change -2 < θ ∧ θ < 2; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hU₀sub : U₀ ⊆ K := Set.Ioo_subset_Icc_self
  have hmin : ∀ θ ∈ S, IsMinOn (fun m ↦ J (m, θ)) K (id θ) := fun θ _ m _ ↦ by
    change J (θ, θ) ≤ J (m, θ); dsimp [J]; linarith [sq_nonneg (m - θ)]
  have huniq : ∀ θ ∈ S, ∀ m ∈ K, IsMinOn (fun m' ↦ J (m', θ)) K m → m = id θ :=
    fun θ hθ m _ hm ↦ by
      have hle : J (m, θ) ≤ J (θ, θ) := hm (hU₀sub (hmemU₀ θ hθ))
      have hzero : (m - θ) ^ 2 = 0 := le_antisymm (by dsimp [J] at hle; linarith) (sq_nonneg _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  have hmain := contDiffOn_of_unique_isMinOn_compact (Ω := Set.univ) (n := ∞)
    isCompact_Icc isOpen_Ioo hU₀sub isOpen_univ hJcd.continuous.continuousOn
    (by simpa using hJcd.contDiffOn) (by simp)
    hmemU₀ (fun _ _ ↦ trivial) hmin huniq (fun θ _ ↦ hHinv θ θ)
  refine ⟨J, K, U₀, S, id, isCompact_Icc, isOpen_Ioo, hU₀sub, ⟨0, by norm_num [S]⟩, hJcd,
    hmemU₀, hmin, huniq, fun θ _ ↦ hHinv θ θ, hmain.1, hmain.2, fun θ _ ↦ ?_⟩
  rw [postOptimalSensitivity_apply, hHess, real_smulRight_id_inverse, hMix]; simp

/-- Hypothesis-sharpness witness for Hessian invertibility: for the smooth quartic family
`J(m, θ) = m^4 / 4 - (θ - 1) * m`, every `θ : ℝ` admits a unique global minimizer `mStar θ` on `ℝ`,
`mStar` is globally continuous and satisfies `paramPartialFDerivM J (mStar θ) θ = 0` everywhere,
yet at `θ = 1` the partial Hessian `paramHessianM J (mStar 1) 1` is non-invertible and `mStar` is
not differentiable at `1`. -/
private theorem exists_singular_hessian_not_differentiableAt_witness :
    ∃ (J : ℝ × ℝ → ℝ) (mStar : ℝ → ℝ),
      (∀ m θ, J (m, θ) = m ^ 4 / 4 - (θ - 1) * m) ∧ ContDiff ℝ ∞ J ∧ Continuous mStar ∧
      (∀ θ, IsMinOn (fun m ↦ J (m, θ)) Set.univ (mStar θ)) ∧
      (∀ θ m, IsMinOn (fun m' ↦ J (m', θ)) Set.univ m → m = mStar θ) ∧
      (∀ θ, paramPartialFDerivM J (mStar θ) θ = 0) ∧
      ¬ (paramHessianM J (mStar 1) 1).IsInvertible ∧ ¬ DifferentiableAt ℝ mStar 1 := by
  let J : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 4 / 4 - (p.2 - 1) * p.1
  have hcube_mono : StrictMono (fun x : ℝ ↦ x ^ 3) := Odd.strictMono_pow (by decide)
  have hcube_surj : Function.Surjective (fun x : ℝ ↦ x ^ 3) := fun y ↦ by
    by_cases hy : 0 ≤ y
    · refine ⟨y ^ ((1 : ℝ) / 3), ?_⟩
      change (y ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = y
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
    · push Not at hy
      refine ⟨-((-y) ^ ((1 : ℝ) / 3)), ?_⟩
      change (-((-y) ^ ((1 : ℝ) / 3))) ^ (3 : ℕ) = y
      have hp : ((-y) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = -y := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ -y)]; norm_num
      calc (-((-y) ^ ((1 : ℝ) / 3))) ^ 3 = -(((-y) ^ ((1 : ℝ) / 3)) ^ 3) := by ring
        _ = y := by rw [hp, neg_neg]
  let cubeHomeo : ℝ ≃ₜ ℝ := (hcube_mono.orderIsoOfSurjective _ hcube_surj).toHomeomorph
  let mStar : ℝ → ℝ := fun θ ↦ cubeHomeo.symm (θ - 1)
  have hmStar_cube : ∀ θ : ℝ, (mStar θ) ^ 3 = θ - 1 := fun θ ↦ cubeHomeo.right_inv (θ - 1)
  have hmStar_one : mStar 1 = 0 := hcube_mono.injective <|
    (hmStar_cube 1).trans (by norm_num : (1 : ℝ) - 1 = (0 : ℝ) ^ 3)
  have hJcd : ContDiff ℝ ∞ J := by
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.1 ^ 4 / 4 - (p.2 - 1) * p.1); fun_prop
  have hpart : ∀ m θ : ℝ, paramPartialFDerivM J m θ =
      (m ^ 3 - (θ - 1)) • ContinuousLinearMap.id ℝ ℝ := fun m θ ↦ by
    rw [real_paramPartialFDerivM_eq_deriv (hJcd.differentiable (by simp) (m, θ))]
    have h1 : HasDerivAt (fun m' : ℝ ↦ m' ^ 4 / 4) (m ^ 3) m := by
      convert (hasDerivAt_pow 4 m).div_const 4 using 1; ring
    have h2 : HasDerivAt (fun m' : ℝ ↦ (θ - 1) * m') (θ - 1) m := by
      simpa using (hasDerivAt_id m).const_mul (θ - 1)
    rw [(h1.fun_sub h2).deriv]
  have hid : ∀ θ m : ℝ, J (m, θ) - J (mStar θ, θ) =
      (m - mStar θ) ^ 2 * ((m + mStar θ) ^ 2 + 2 * (mStar θ) ^ 2) / 4 := fun θ m ↦ by
    dsimp [J]; rw [(hmStar_cube θ).symm]; ring
  have hmin : ∀ θ : ℝ, IsMinOn (fun m ↦ J (m, θ)) Set.univ (mStar θ) := fun θ m _ ↦ by
    change J (mStar θ, θ) ≤ J (m, θ)
    have hnn : 0 ≤ (m - mStar θ) ^ 2 * ((m + mStar θ) ^ 2 + 2 * (mStar θ) ^ 2) / 4 := by
      positivity
    linarith [hid θ m]
  have huniq : ∀ θ m : ℝ, IsMinOn (fun m' ↦ J (m', θ)) Set.univ m → m = mStar θ :=
    fun θ m hm ↦ by
      have hle : J (m, θ) ≤ J (mStar θ, θ) := hm trivial
      have hprod_eq : (m - mStar θ) ^ 2 * ((m + mStar θ) ^ 2 + 2 * (mStar θ) ^ 2) = 0 :=
        le_antisymm (by linarith [hid θ m]) (by positivity)
      rcases mul_eq_zero.mp hprod_eq with h1 | h2
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
      · have hmStar0 : mStar θ = 0 := sq_eq_zero_iff.mp
          (le_antisymm (by nlinarith [sq_nonneg (m + mStar θ)]) (sq_nonneg _))
        have hm0 : (m + 0) ^ 2 = 0 := by simpa [hmStar0] using h2
        linarith [sq_eq_zero_iff.mp hm0]
  have hHess1 : paramHessianM J (mStar 1) 1 = 0 := by
    have hp : HasDerivAt (fun m' : ℝ ↦ m' ^ 3) 0 0 := by simpa using hasDerivAt_pow 3 (0 : ℝ)
    rw [hmStar_one, paramHessianM_def, show (fun m' ↦ paramPartialFDerivM J m' 1) =
        fun m' : ℝ ↦ (m' ^ 3) • ContinuousLinearMap.id ℝ ℝ from funext fun m' ↦ by
          simpa using hpart m' 1, real_fderiv_smul_id hp]
    exact ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp
  have hnot_inv : ¬ (paramHessianM J (mStar 1) 1).IsInvertible := by
    rw [hHess1, ContinuousLinearMap.isInvertible_zero_iff]
    exact fun ⟨hsub, _⟩ ↦ zero_ne_one (hsub.elim (0 : ℝ) 1)
  have hnot_diff : ¬ DifferentiableAt ℝ mStar 1 := fun hdiff ↦ by
    have hd_cube := (hasDerivAt_pow 3 (mStar 1)).comp 1 hdiff.hasDerivAt
    rw [show ((fun x : ℝ ↦ x ^ 3) ∘ mStar) = fun θ : ℝ ↦ θ - 1 from funext hmStar_cube] at hd_cube
    have h10 := hd_cube.unique (by simpa using (hasDerivAt_id (1 : ℝ)).sub_const 1)
    rw [hmStar_one] at h10; norm_num at h10
  refine ⟨J, mStar, fun _ _ ↦ rfl, hJcd,
    cubeHomeo.continuous_symm.comp (continuous_id.sub continuous_const),
    hmin, huniq, fun θ ↦ ?_, hnot_inv, hnot_diff⟩
  rw [hpart, hmStar_cube, sub_self, zero_smul]

/-- Hypothesis-sharpness witness for compactness in `continuousWithinAt_of_unique_isMinOn_compact`:
for `J(m, θ) = 3 * m^4 - 4 * (5 - 2 * θ) * m^3 + 6 * (3 - θ) * (2 - θ) * m^2` on the open bounded
interval `U₀ = (-2, 2)` and compact parameter interval `S = [3/4, 5/4]`, every `θ ∈ S` has a unique
minimizer `mStar θ ∈ U₀` on `U₀` with invertible (strictly positive) partial Hessian
`paramHessianM J (mStar θ) θ`, yet `mStar` is discontinuous within `S` at `θ₀ = 1`. -/
private theorem exists_open_unique_isMinOn_not_continuousWithinAt_witness :
    ∃ (J : ℝ × ℝ → ℝ) (U₀ S : Set ℝ) (mStar : ℝ → ℝ),
      U₀ = Set.Ioo (-2) 2 ∧ S = Set.Icc (3 / 4) (5 / 4) ∧
      (∀ m θ, J (m, θ) =
        3 * m ^ 4 - 4 * (5 - 2 * θ) * m ^ 3 + 6 * (3 - θ) * (2 - θ) * m ^ 2) ∧
      ContDiff ℝ ∞ J ∧ (1 : ℝ) ∈ S ∧ (∀ θ ∈ S, mStar θ ∈ U₀) ∧
      (∀ θ ∈ S, IsMinOn (fun m ↦ J (m, θ)) U₀ (mStar θ)) ∧
      (∀ θ ∈ S, ∀ m ∈ U₀, IsMinOn (fun m' ↦ J (m', θ)) U₀ m → m = mStar θ) ∧
      (∀ θ ∈ S, (paramHessianM J (mStar θ) θ).IsInvertible) ∧ ¬ ContinuousWithinAt mStar S 1 := by
  classical
  let J : ℝ × ℝ → ℝ := fun p ↦
    3 * p.1 ^ 4 - 4 * (5 - 2 * p.2) * p.1 ^ 3 + 6 * (3 - p.2) * (2 - p.2) * p.1 ^ 2
  let U₀ : Set ℝ := Set.Ioo (-2) 2
  let S : Set ℝ := Set.Icc (3 / 4) (5 / 4)
  let mStar : ℝ → ℝ := fun θ ↦ if θ ≤ 1 then 0 else 3 - θ
  have hJcd : ContDiff ℝ ∞ J := by
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
      3 * p.1 ^ 4 - 4 * (5 - 2 * p.2) * p.1 ^ 3 + 6 * (3 - p.2) * (2 - p.2) * p.1 ^ 2); fun_prop
  have hmemU₀ : ∀ θ ∈ S, mStar θ ∈ U₀ := fun θ hθ ↦ by
    dsimp [mStar, U₀]; split_ifs with hle
    · norm_num
    · exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hid₁ : ∀ m θ : ℝ, J (m, θ) =
      m ^ 2 * (3 * (m - 2 / 3 * (5 - 2 * θ)) ^ 2 + 2 / 3 * (1 - θ) * (4 - θ)) :=
    fun m θ ↦ by dsimp [J]; ring
  have hid₂ : ∀ m θ : ℝ, J (m, θ) - J (3 - θ, θ) =
      (m - (3 - θ)) ^ 2 *
        (3 * (m + 1 / 3 * (θ - 1)) ^ 2 + 2 / 3 * (5 - 2 * θ) * (θ - 1)) :=
    fun m θ ↦ by dsimp [J]; ring
  have hmin : ∀ θ ∈ S, IsMinOn (fun m ↦ J (m, θ)) U₀ (mStar θ) := fun θ hθ m _ ↦ by
    change J (mStar θ, θ) ≤ J (m, θ); dsimp [mStar]; split_ifs with hle
    · rw [show J (0, θ) = 0 by dsimp [J]; ring, hid₁]
      have hpt : 0 ≤ 2 / 3 * (1 - θ) * (4 - θ) := by nlinarith [hθ.1, hle]
      exact mul_nonneg (sq_nonneg m) (by positivity)
    · push Not at hle
      have hpt : 0 ≤ 2 / 3 * (5 - 2 * θ) * (θ - 1) := by nlinarith [hθ.2, hle]
      have hdiff : 0 ≤ J (m, θ) - J (3 - θ, θ) := by
        rw [hid₂]; exact mul_nonneg (sq_nonneg _) (by positivity)
      linarith
  have huniq : ∀ θ ∈ S, ∀ m ∈ U₀, IsMinOn (fun m' ↦ J (m', θ)) U₀ m → m = mStar θ :=
    fun θ hθ m hmU₀ hm_min ↦ by
      have hle_val : J (m, θ) ≤ J (mStar θ, θ) := hm_min (hmemU₀ θ hθ)
      dsimp [mStar] at hle_val ⊢; split_ifs with hle
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, show J (0, θ) = 0 by dsimp [J]; ring,
          hid₁] at hle_val
        rcases lt_or_eq_of_le hle with hlt1 | rfl
        · have hbr : 0 < 3 * (m - 2 / 3 * (5 - 2 * θ)) ^ 2 + 2 / 3 * (1 - θ) * (4 - θ) := by
            nlinarith [hθ.1, hlt1, sq_nonneg (m - 2 / 3 * (5 - 2 * θ))]
          exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_left hle_val hbr)
            (sq_nonneg m))
        · have hm2_ne : m - 2 ≠ 0 := by linarith [hmU₀.2]
          have hbr : 0 < 3 * (m - 2) ^ 2 := by positivity
          exact sq_eq_zero_iff.mp (le_antisymm
            (nonpos_of_mul_nonpos_left (by linarith : m ^ 2 * (3 * (m - 2) ^ 2) ≤ 0) hbr)
            (sq_nonneg m))
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle] at hle_val; push Not at hle
        have hbr : 0 < 3 * (m + 1 / 3 * (θ - 1)) ^ 2 + 2 / 3 * (5 - 2 * θ) * (θ - 1) := by
          nlinarith [hθ.2, hle, sq_nonneg (m + 1 / 3 * (θ - 1))]
        have hdiff_le : J (m, θ) - J (3 - θ, θ) ≤ 0 := by linarith
        rw [hid₂] at hdiff_le
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp
          (le_antisymm (nonpos_of_mul_nonpos_left hdiff_le hbr) (sq_nonneg _)))
  have hpart : ∀ m θ : ℝ, paramPartialFDerivM J m θ =
      (12 * m ^ 3 - 12 * (5 - 2 * θ) * m ^ 2 + 12 * (3 - θ) * (2 - θ) * m) •
        ContinuousLinearMap.id ℝ ℝ := fun m θ ↦ by
    rw [real_paramPartialFDerivM_eq_deriv (hJcd.differentiable (by simp) (m, θ))]
    have h1 : HasDerivAt (fun m' : ℝ ↦ 3 * m' ^ 4) (12 * m ^ 3) m := by
      convert (hasDerivAt_pow 4 m).const_mul 3 using 1; ring
    have h2 : HasDerivAt (fun m' : ℝ ↦ 4 * (5 - 2 * θ) * m' ^ 3)
        (12 * (5 - 2 * θ) * m ^ 2) m := by
      convert (hasDerivAt_pow 3 m).const_mul (4 * (5 - 2 * θ)) using 1; ring
    have h3 : HasDerivAt (fun m' : ℝ ↦ 6 * (3 - θ) * (2 - θ) * m' ^ 2)
        (12 * (3 - θ) * (2 - θ) * m) m := by
      convert (hasDerivAt_pow 2 m).const_mul (6 * (3 - θ) * (2 - θ)) using 1; ring
    rw [((h1.fun_sub h2).fun_add h3).deriv]
  have hHess : ∀ m θ : ℝ, paramHessianM J m θ =
      (36 * m ^ 2 - 24 * (5 - 2 * θ) * m + 12 * (3 - θ) * (2 - θ)) •
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)) := fun m θ ↦ by
    have h1 : HasDerivAt (fun m' : ℝ ↦ 12 * m' ^ 3) (36 * m ^ 2) m := by
      convert (hasDerivAt_pow 3 m).const_mul 12 using 1; ring
    have h2 : HasDerivAt (fun m' : ℝ ↦ 12 * (5 - 2 * θ) * m' ^ 2)
        (24 * (5 - 2 * θ) * m) m := by
      convert (hasDerivAt_pow 2 m).const_mul (12 * (5 - 2 * θ)) using 1; ring
    have h3 : HasDerivAt (fun m' : ℝ ↦ 12 * (3 - θ) * (2 - θ) * m')
        (12 * (3 - θ) * (2 - θ)) m := by
      simpa using (hasDerivAt_id' m).const_mul (12 * (3 - θ) * (2 - θ))
    rw [paramHessianM_def, show (fun m' ↦ paramPartialFDerivM J m' θ) = fun m' : ℝ ↦
        (12 * m' ^ 3 - 12 * (5 - 2 * θ) * m' ^ 2 + 12 * (3 - θ) * (2 - θ) * m') •
          ContinuousLinearMap.id ℝ ℝ from funext fun m' ↦ hpart m' θ,
      real_fderiv_smul_id ((h1.fun_sub h2).fun_add h3)]
  have hHinv : ∀ θ ∈ S, (paramHessianM J (mStar θ) θ).IsInvertible := fun θ hθ ↦ by
    rw [hHess]
    have hscal_ne : 36 * (mStar θ) ^ 2 - 24 * (5 - 2 * θ) * mStar θ +
        12 * (3 - θ) * (2 - θ) ≠ 0 := by
      dsimp [mStar]; split_ifs with hle
      · nlinarith [hθ.1, hle]
      · push Not at hle; nlinarith [hθ.2, hle]
    exact (ContinuousLinearMap.isInvertible_smul_iff hscal_ne).mpr real_smulRight_id_isInvertible
  have hnot_cont : ¬ ContinuousWithinAt mStar S 1 := fun hcont ↦ by
    rcases (Metric.continuousWithinAt_iff.mp hcont) 1 zero_lt_one with ⟨δ, hδ, hball⟩
    let θ' : ℝ := min (5 / 4) (1 + δ / 2)
    have hθ'S : θ' ∈ S := ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩
    have hgt1 : 1 < θ' := lt_min (by norm_num) (by linarith)
    have hdist_θ' : dist θ' 1 < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_right (5 / 4) (1 + δ / 2)]
    have hdist_m := hball hθ'S hdist_θ'
    have hm1 : mStar 1 = 0 := by simp [mStar]
    have hmθ' : mStar θ' = 3 - θ' := ite_eq_right_iff.mpr fun hle ↦ absurd hgt1 (not_lt_of_ge hle)
    rw [hm1, hmθ', Real.dist_eq, sub_zero, abs_of_pos (by linarith [hθ'S.2])] at hdist_m
    linarith [hθ'S.2]
  exact ⟨J, U₀, S, mStar, rfl, rfl, fun _ _ ↦ rfl, hJcd,
    ⟨by norm_num, by norm_num⟩, hmemU₀, hmin, huniq, hHinv, hnot_cont⟩

end Witnesses

end PaperLib.Optimization
