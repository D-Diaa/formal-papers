module

public import PaperLib.Statistics.Estimation.DensityPowerDivergence.Basic
public import PaperLib.Statistics.Estimation.DensityPowerDivergence.Multinomial
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Order.Filter.Extr
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Restricted Minimum Density Power Divergence Estimators, Chi-Squared Tests, and Influence Functions

This module formalizes the general parametric multinomial theory of unconstrained and linearly
restricted minimum density power divergence (DPD) estimators, their Karush–Kuhn–Tucker (KKT)
stationarity equations and first-order Bahadur linearizations, their exact population Gâteaux
influence functions, and the asymptotic chi-squared limit laws of Rao-type score and two-parameter
DPD test statistics.

## Main declarations

* `PaperLib.ProbabilityTheory.IsRegularMultinomialModel`,
  `PaperLib.ProbabilityTheory.IsRegularMultinomialModel.sum_deriv_eq_zero`,
  `PaperLib.ProbabilityTheory.IsRegularMultinomialModel.posDef_dpdInfoMatrix`,
  `PaperLib.ProbabilityTheory.IsRegularMultinomialModel.posDef_dpdScoreCovMatrix`.
* `PaperLib.ProbabilityTheory.multinomialRestrictedSet`,
  `PaperLib.ProbabilityTheory.multinomialMDPDE`,
  `PaperLib.ProbabilityTheory.multinomialRestrictedMDPDE`,
  `PaperLib.ProbabilityTheory.aemeasurable_comp_multinomialEmpiricalProb`.
* `PaperLib.ProbabilityTheory.exists_isMinOn_and_tendsto_multinomialMDPDE`,
  `PaperLib.ProbabilityTheory.exists_isMinOn_and_tendsto_multinomialRestrictedMDPDE`,
  `PaperLib.ProbabilityTheory.multinomialMDPDE_self`,
  `PaperLib.ProbabilityTheory.multinomialRestrictedMDPDE_self`,
  `PaperLib.ProbabilityTheory.hasFDerivAt_discreteDPD_model`,
  `PaperLib.ProbabilityTheory.dpdScoreVec_eq_zero_of_isMinOn`,
  `PaperLib.ProbabilityTheory.existsUnique_kkt_of_isMinOn_multinomialRestrictedSet`,
  `PaperLib.ProbabilityTheory.exists_norm_dpdScoreVec_linearization_le`.
* `PaperLib.ProbabilityTheory.dpdUnconstrainedIF`, `PaperLib.ProbabilityTheory.dpdRestrictedIF`,
  `PaperLib.ProbabilityTheory.inner_dpdRestrictedIF_eq_zero`,
  `PaperLib.ProbabilityTheory.exists_norm_multinomialMDPDE_sub_linear_le`,
  `PaperLib.ProbabilityTheory.exists_norm_multinomialRestrictedMDPDE_sub_linear_le`,
  `PaperLib.ProbabilityTheory.hasDerivAt_multinomialMDPDE_contamination`,
  `PaperLib.ProbabilityTheory.hasDerivAt_multinomialRestrictedMDPDE_contamination`.

## References

* A. Basu, I. R. Harris, N. L. Hjort, and M. C. Jones, *Robust and efficient estimation by
  minimising a density power divergence*, Biometrika **85** (1998), 549–559.
  DOI: `10.1093/biomet/85.3.549`.
* A. Basu, A. Mandal, N. Martín, and L. Pardo, *Testing statistical hypotheses based on the
  density power divergence*, Ann. Inst. Statist. Math. **65** (2012), 319–348.
  DOI: `10.1007/s10463-012-0372-y`.
* A. Basu, A. Mandal, N. Martín, and L. Pardo, *Testing composite hypothesis based on the
  density power divergence*, Sankhya B (2017). DOI: `10.1007/s13571-017-0143-0`.
* A. Ghosh and A. Basu, *Robust estimation for independent non-homogeneous observations using
  density power divergence with applications to linear regression*, Electron. J. Stat. **7** (2013),
  2420–2456. DOI: `10.1214/13-ejs847`.
-/

public section

open Convexity Filter MeasureTheory PaperLib.InformationTheory ProbabilityTheory Set
open TauCeti.Probability WithLp
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Regular Parametric Multinomial Models and Global Argmin Estimators -/

section RegularModelAndEstimators

/-- Regularity predicate for a finite-dimensional parametric multinomial family
`π : EuclideanSpace ℝ I₀ → ι → ℝ` with parameter space `Θ` and Jacobian matrix `W`:
`Θ` is open, `π θ` lies in the open probability simplex on `Θ`, `π` has continuous full-column-rank
Fréchet Jacobian `W`, `π` is injective on `Θ`, and `π` satisfies boundary coercivity (outside a
compact subset `K ⊆ Θ`, at least one cell probability drops below `η`). -/
def IsRegularMultinomialModel {ι I₀ : Type*} [Fintype ι]
    [Fintype I₀] [DecidableEq I₀]
    (Θ : Set (EuclideanSpace ℝ I₀)) (π : EuclideanSpace ℝ I₀ → ι → ℝ)
    (W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ) : Prop :=
  IsOpen Θ ∧
  (∀ θ ∈ Θ, (∀ j, 0 < π θ j) ∧ ∑ j, π θ j = 1) ∧
  (∀ θ ∈ Θ, ∀ j : ι,
    HasFDerivAt (fun θ' ↦ π θ' j)
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp
        (LinearMap.toContinuousLinearMap (W θ).toEuclideanLin)) θ) ∧
  (∀ j r, ContinuousOn (fun θ ↦ W θ j r) Θ) ∧
  (∀ θ ∈ Θ, Function.Injective (W θ).mulVec) ∧
  Set.InjOn π Θ ∧
  (∀ η : ℝ, 0 < η → ∃ K : Set (EuclideanSpace ℝ I₀),
    IsCompact K ∧ K ⊆ Θ ∧ ∀ θ ∈ Θ, θ ∉ K → ∃ j : ι, π θ j ≤ η)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsRegularMultinomialModel`. -/
theorem isRegularMultinomialModel_def {ι I₀ : Type*} [Fintype ι]
    [Fintype I₀] [DecidableEq I₀]
    (Θ : Set (EuclideanSpace ℝ I₀)) (π : EuclideanSpace ℝ I₀ → ι → ℝ)
    (W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ) :
    IsRegularMultinomialModel Θ π W =
      (IsOpen Θ ∧
        (∀ θ ∈ Θ, (∀ j, 0 < π θ j) ∧ ∑ j, π θ j = 1) ∧
        (∀ θ ∈ Θ, ∀ j : ι,
          HasFDerivAt (fun θ' ↦ π θ' j)
            ((EuclideanSpace.proj (𝕜 := ℝ) j).comp
              (LinearMap.toContinuousLinearMap (W θ).toEuclideanLin)) θ) ∧
        (∀ j r, ContinuousOn (fun θ ↦ W θ j r) Θ) ∧
        (∀ θ ∈ Θ, Function.Injective (W θ).mulVec) ∧
        Set.InjOn π Θ ∧
        (∀ η : ℝ, 0 < η → ∃ K : Set (EuclideanSpace ℝ I₀),
          IsCompact K ∧ K ⊆ Θ ∧ ∀ θ ∈ Θ, θ ∉ K → ∃ j : ι, π θ j ≤ η)) := by rfl

/-- Equivalence unfolding `PaperLib.ProbabilityTheory.IsRegularMultinomialModel`. -/
theorem isRegularMultinomialModel_iff {ι I₀ : Type*} [Fintype ι]
    [Fintype I₀] [DecidableEq I₀]
    {Θ : Set (EuclideanSpace ℝ I₀)} {π : EuclideanSpace ℝ I₀ → ι → ℝ}
    {W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ} :
    IsRegularMultinomialModel Θ π W ↔
      IsOpen Θ ∧
      (∀ θ ∈ Θ, (∀ j, 0 < π θ j) ∧ ∑ j, π θ j = 1) ∧
      (∀ θ ∈ Θ, ∀ j : ι,
        HasFDerivAt (fun θ' ↦ π θ' j)
          ((EuclideanSpace.proj (𝕜 := ℝ) j).comp
            (LinearMap.toContinuousLinearMap (W θ).toEuclideanLin)) θ) ∧
      (∀ j r, ContinuousOn (fun θ ↦ W θ j r) Θ) ∧
      (∀ θ ∈ Θ, Function.Injective (W θ).mulVec) ∧
      Set.InjOn π Θ ∧
      (∀ η : ℝ, 0 < η → ∃ K : Set (EuclideanSpace ℝ I₀),
        IsCompact K ∧ K ⊆ Θ ∧ ∀ θ ∈ Θ, θ ∉ K → ∃ j : ι, π θ j ≤ η) := by exact Iff.rfl

namespace IsRegularMultinomialModel

section BasicAccessors

variable {ι I₀ : Type*} [Fintype ι] [Fintype I₀] [DecidableEq I₀]
  {Θ : Set (EuclideanSpace ℝ I₀)} {π : EuclideanSpace ℝ I₀ → ι → ℝ}
  {W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ}

/-- Openness of `Θ`. -/
theorem isOpen (h : IsRegularMultinomialModel Θ π W) : IsOpen Θ := by exact h.1
/-- Strict positivity of `π θ j` on `Θ`. -/
theorem pos (h : IsRegularMultinomialModel Θ π W) {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ) (j : ι) :
    0 < π θ j := by exact (h.2.1 θ hθ).1 j
/-- Simplex normalization `∑ j, π θ j = 1` on `Θ`. -/
theorem sum_eq_one (h : IsRegularMultinomialModel Θ π W) {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ) :
    ∑ j, π θ j = 1 := by exact (h.2.1 θ hθ).2
/-- Coordinate Fréchet derivative of `θ' ↦ π θ' j` at `θ ∈ Θ`. -/
theorem hasFDerivAt_apply (h : IsRegularMultinomialModel Θ π W) {θ : EuclideanSpace ℝ I₀}
    (hθ : θ ∈ Θ) (j : ι) :
    HasFDerivAt (fun θ' ↦ π θ' j) ((EuclideanSpace.proj (𝕜 := ℝ) j).comp
      (LinearMap.toContinuousLinearMap (W θ).toEuclideanLin)) θ := by exact h.2.2.1 θ hθ j
/-- Continuity of `θ ↦ W θ j r` on `Θ`. -/
theorem continuousOn_deriv (h : IsRegularMultinomialModel Θ π W) (j : ι) (r : I₀) :
    ContinuousOn (fun θ ↦ W θ j r) Θ := by exact h.2.2.2.1 j r
/-- Full column rank (`Function.Injective (W θ).mulVec`) on `Θ`. -/
theorem mulVec_injective (h : IsRegularMultinomialModel Θ π W) {θ : EuclideanSpace ℝ I₀}
    (hθ : θ ∈ Θ) : Function.Injective (W θ).mulVec := by exact h.2.2.2.2.1 θ hθ
/-- Global identifiability (`Set.InjOn π Θ`). -/
theorem injOn (h : IsRegularMultinomialModel Θ π W) : Set.InjOn π Θ := by exact h.2.2.2.2.2.1
/-- Boundary coercivity near the simplex boundary. -/
theorem exists_compact_coercive (h : IsRegularMultinomialModel Θ π W) {η : ℝ} (hη : 0 < η) :
    ∃ K : Set (EuclideanSpace ℝ I₀),
      IsCompact K ∧ K ⊆ Θ ∧ ∀ θ ∈ Θ, θ ∉ K → ∃ j : ι, π θ j ≤ η := by exact h.2.2.2.2.2.2 η hη
/-- Continuity of `θ ↦ π θ j` at `θ ∈ Θ`. -/
theorem continuousAt_apply (h : IsRegularMultinomialModel Θ π W) {θ : EuclideanSpace ℝ I₀}
    (hθ : θ ∈ Θ) (j : ι) : ContinuousAt (fun θ' ↦ π θ' j) θ :=
  (h.hasFDerivAt_apply hθ j).continuousAt
/-- Continuity of `θ ↦ π θ j` on `Θ`. -/
theorem continuousOn_apply (h : IsRegularMultinomialModel Θ π W) (j : ι) :
    ContinuousOn (fun θ ↦ π θ j) Θ := fun _ hθ ↦ (h.continuousAt_apply hθ j).continuousWithinAt

/-- Every column of `W θ` sums to zero on `Θ`, derived automatically from `∑ j, π θ' j = 1` on
the open set `Θ`. -/
theorem sum_deriv_eq_zero (h : IsRegularMultinomialModel Θ π W) {θ : EuclideanSpace ℝ I₀}
    (hθ : θ ∈ Θ) (r : I₀) : ∑ j : ι, W θ j r = 0 := by
  have hsum_deriv : HasFDerivAt (fun θ' ↦ ∑ j : ι, π θ' j)
      (∑ j : ι, (EuclideanSpace.proj (𝕜 := ℝ) j).comp
        (LinearMap.toContinuousLinearMap (W θ).toEuclideanLin)) θ :=
    HasFDerivAt.fun_sum fun j _ ↦ h.hasFDerivAt_apply hθ j
  have hconst' : HasFDerivAt (fun θ' ↦ ∑ j : ι, π θ' j) 0 θ :=
    (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) θ).congr_of_eventuallyEq <| by
      filter_upwards [h.isOpen.mem_nhds hθ] with θ' hθ'; exact h.sum_eq_one hθ'
  let e_r : EuclideanSpace ℝ I₀ := EuclideanSpace.single r 1
  have heval := congr_arg (fun L : EuclideanSpace ℝ I₀ →L[ℝ] ℝ ↦ L e_r) (hsum_deriv.unique hconst')
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply, zero_apply] at heval
  rw [← heval]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change W θ j r = ((W θ).mulVec e_r.ofLp) j
  simp [e_r, Matrix.mulVec, dotProduct]

/-- Vector-valued Fréchet derivative of `θ' ↦ WithLp.toLp 2 (π θ')` at `θ ∈ Θ`. -/
theorem hasFDerivAt_toLp (h : IsRegularMultinomialModel Θ π W) {θ : EuclideanSpace ℝ I₀}
    (hθ : θ ∈ Θ) :
    HasFDerivAt (fun θ' ↦ WithLp.toLp 2 (π θ'))
      (LinearMap.toContinuousLinearMap (W θ).toEuclideanLin) θ := by
  classical
  have hsum : HasFDerivAt
      (fun θ' ↦ ∑ j : ι, π θ' j • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ ι))
      (∑ j : ι, ((EuclideanSpace.proj (𝕜 := ℝ) j).comp
        (LinearMap.toContinuousLinearMap (W θ).toEuclideanLin)).smulRight
          (EuclideanSpace.single j (1 : ℝ))) θ :=
    HasFDerivAt.fun_sum fun j _ ↦ (h.hasFDerivAt_apply hθ j).smul_const _
  rw [show (fun θ' ↦ ∑ j : ι, π θ' j • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ ι)) =
      fun θ' ↦ WithLp.toLp 2 (π θ') by ext θ' k; simp [Pi.single_apply],
    show (∑ j : ι, ((EuclideanSpace.proj (𝕜 := ℝ) j).comp
      (LinearMap.toContinuousLinearMap (W θ).toEuclideanLin)).smulRight
        (EuclideanSpace.single j (1 : ℝ))) =
      LinearMap.toContinuousLinearMap (W θ).toEuclideanLin by ext v k; simp [Pi.single_apply]]
    at hsum
  exact hsum

end BasicAccessors

section Accessors

variable {ι I₀ : Type*} [Fintype ι] [DecidableEq ι] [Fintype I₀] [DecidableEq I₀]
  {Θ : Set (EuclideanSpace ℝ I₀)} {π : EuclideanSpace ℝ I₀ → ι → ℝ}
  {W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ}

/-- Strict positive definiteness of `dpdInfoMatrix β (π θ) (W θ)` at every `θ ∈ Θ`. -/
theorem posDef_dpdInfoMatrix (h : IsRegularMultinomialModel Θ π W) (β : ℝ)
    {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ) : (dpdInfoMatrix β (π θ) (W θ)).PosDef :=
  PaperLib.ProbabilityTheory.posDef_dpdInfoMatrix β (h.pos hθ) (h.mulVec_injective hθ)

/-- Strict positive definiteness of `dpdScoreCovMatrix β (π θ) (W θ)` at every `θ ∈ Θ`. -/
theorem posDef_dpdScoreCovMatrix (h : IsRegularMultinomialModel Θ π W) (β : ℝ)
    {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ) : (dpdScoreCovMatrix β (π θ) (W θ)).PosDef :=
  PaperLib.ProbabilityTheory.posDef_dpdScoreCovMatrix β (h.pos hθ) (h.sum_eq_one hθ)
    (h.sum_deriv_eq_zero hθ) (h.mulVec_injective hθ)

end Accessors

end IsRegularMultinomialModel

/-- Linearly constrained parameter subset `{θ ∈ Θ | ⟪m, θ⟫ - d = 0}`. -/
def multinomialRestrictedSet {I₀ : Type*} [Fintype I₀] (Θ : Set (EuclideanSpace ℝ I₀))
    (m : EuclideanSpace ℝ I₀) (d : ℝ) : Set (EuclideanSpace ℝ I₀) :=
  {θ ∈ Θ | ⟪m, θ⟫ - d = 0}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.multinomialRestrictedSet`. -/
theorem multinomialRestrictedSet_def {I₀ : Type*} [Fintype I₀] (Θ : Set (EuclideanSpace ℝ I₀))
    (m : EuclideanSpace ℝ I₀) (d : ℝ) :
    multinomialRestrictedSet Θ m d = {θ ∈ Θ | ⟪m, θ⟫ - d = 0} := by rfl

/-- Membership characterization of `PaperLib.ProbabilityTheory.multinomialRestrictedSet`. -/
@[simp, grind =]
theorem mem_multinomialRestrictedSet_iff {I₀ : Type*} [Fintype I₀]
    {Θ : Set (EuclideanSpace ℝ I₀)} {m : EuclideanSpace ℝ I₀} {d : ℝ}
    {θ : EuclideanSpace ℝ I₀} :
    θ ∈ multinomialRestrictedSet Θ m d ↔ θ ∈ Θ ∧ ⟪m, θ⟫ - d = 0 := by exact Iff.rfl

/-- Global unconstrained multinomial minimum density power divergence estimator (MDPDE) on `Θ`,
returning an `IsMinOn` minimizer of `θ' ↦ discreteDPD β pHat (π θ')` over `Θ` when one exists and
the fallback parameter `θ_def` otherwise. -/
noncomputable def multinomialMDPDE {ι I₀ : Type*} [Fintype ι]
    (Θ : Set (EuclideanSpace ℝ I₀)) (θ_def : EuclideanSpace ℝ I₀) (β : ℝ)
    (π : EuclideanSpace ℝ I₀ → ι → ℝ) (pHat : ι → ℝ) : EuclideanSpace ℝ I₀ :=
  @dite _ (∃ θ ∈ Θ, IsMinOn (fun θ' ↦ discreteDPD β pHat (π θ')) Θ θ) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ θ_def)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.multinomialMDPDE`. -/
theorem multinomialMDPDE_def {ι I₀ : Type*} [Fintype ι]
    (Θ : Set (EuclideanSpace ℝ I₀)) (θ_def : EuclideanSpace ℝ I₀) (β : ℝ)
    (π : EuclideanSpace ℝ I₀ → ι → ℝ) (pHat : ι → ℝ) :
    multinomialMDPDE Θ θ_def β π pHat =
      @dite _ (∃ θ ∈ Θ, IsMinOn (fun θ' ↦ discreteDPD β pHat (π θ')) Θ θ)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ θ_def) := by
  rfl

/-- Whenever `θ' ↦ discreteDPD β pHat (π θ')` attains a minimum on `Θ`, `multinomialMDPDE` lies in
`Θ` and achieves that minimum. -/
theorem isMinOn_multinomialMDPDE_of_exists {ι I₀ : Type*} [Fintype ι]
    {Θ : Set (EuclideanSpace ℝ I₀)} (θ_def : EuclideanSpace ℝ I₀) {β : ℝ}
    {π : EuclideanSpace ℝ I₀ → ι → ℝ} {pHat : ι → ℝ}
    (hex : ∃ θ ∈ Θ, IsMinOn (fun θ' ↦ discreteDPD β pHat (π θ')) Θ θ) :
    multinomialMDPDE Θ θ_def β π pHat ∈ Θ ∧
      IsMinOn (fun θ' ↦ discreteDPD β pHat (π θ')) Θ (multinomialMDPDE Θ θ_def β π pHat) := by
  have heq : multinomialMDPDE Θ θ_def β π pHat = hex.choose := by
    rw [multinomialMDPDE_def, dite_eq_left hex]
  rw [heq]
  exact hex.choose_spec

/-- Global linearly restricted multinomial minimum density power divergence estimator (RMDPDE) on
`multinomialRestrictedSet Θ m d`, with fallback `θ_def`. -/
noncomputable def multinomialRestrictedMDPDE {ι I₀ : Type*} [Fintype ι] [Fintype I₀]
    (Θ : Set (EuclideanSpace ℝ I₀)) (θ_def : EuclideanSpace ℝ I₀) (β : ℝ)
    (m : EuclideanSpace ℝ I₀) (d : ℝ) (π : EuclideanSpace ℝ I₀ → ι → ℝ) (pHat : ι → ℝ) :
    EuclideanSpace ℝ I₀ :=
  multinomialMDPDE (multinomialRestrictedSet Θ m d) θ_def β π pHat

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.multinomialRestrictedMDPDE`. -/
theorem multinomialRestrictedMDPDE_def {ι I₀ : Type*} [Fintype ι] [Fintype I₀]
    (Θ : Set (EuclideanSpace ℝ I₀)) (θ_def : EuclideanSpace ℝ I₀) (β : ℝ)
    (m : EuclideanSpace ℝ I₀) (d : ℝ) (π : EuclideanSpace ℝ I₀ → ι → ℝ) (pHat : ι → ℝ) :
    multinomialRestrictedMDPDE Θ θ_def β m d π pHat =
      multinomialMDPDE (multinomialRestrictedSet Θ m d) θ_def β π pHat := by rfl

/-- Whenever `θ' ↦ discreteDPD β pHat (π θ')` attains a minimum on `multinomialRestrictedSet Θ m d`,
`multinomialRestrictedMDPDE` lies in `multinomialRestrictedSet Θ m d` and achieves that minimum. -/
theorem isMinOn_multinomialRestrictedMDPDE_of_exists {ι I₀ : Type*} [Fintype ι] [Fintype I₀]
    {Θ : Set (EuclideanSpace ℝ I₀)} (θ_def : EuclideanSpace ℝ I₀) {β : ℝ}
    {m : EuclideanSpace ℝ I₀} {d : ℝ} {π : EuclideanSpace ℝ I₀ → ι → ℝ} {pHat : ι → ℝ}
    (hex : ∃ θ ∈ multinomialRestrictedSet Θ m d,
      IsMinOn (fun θ' ↦ discreteDPD β pHat (π θ')) (multinomialRestrictedSet Θ m d) θ) :
    multinomialRestrictedMDPDE Θ θ_def β m d π pHat ∈ multinomialRestrictedSet Θ m d ∧
      IsMinOn (fun θ' ↦ discreteDPD β pHat (π θ')) (multinomialRestrictedSet Θ m d)
        (multinomialRestrictedMDPDE Θ θ_def β m d π pHat) :=
  isMinOn_multinomialMDPDE_of_exists θ_def hex

/-- Any deterministic functional `F : (ι → ℝ) → E` applied to the empirical probability vector of
an `AEMeasurable` finite-category count vector `counts : Ω → ι → ℕ` is automatically `AEMeasurable`
because `ι → ℕ` is a countable discrete measurable space. -/
theorem aemeasurable_comp_multinomialEmpiricalProb {Ω ι E : Type*} [MeasurableSpace Ω]
    [Finite ι] [MeasurableSpace E] {P : Measure Ω} {counts : Ω → ι → ℕ}
    (hcounts : AEMeasurable counts P) (N : ℕ) (F : (ι → ℝ) → E) :
    AEMeasurable (fun ω ↦ F (fun j ↦ multinomialEmpiricalProb N (counts ω) j)) P :=
  (Measurable.of_discrete (f := fun k : ι → ℕ ↦
    F (fun j ↦ multinomialEmpiricalProb N k j))).comp_aemeasurable hcounts

end RegularModelAndEstimators

/-! ### 2. Deterministic Existence, Continuity, KKT Equations, and Score Linearization -/

section DeterministicExistenceAndFermat

variable {ι I₀ : Type*} [Fintype ι] [Fintype I₀] [DecidableEq I₀]

private lemma univ_nonempty_of_isRegular {Θ : Set (EuclideanSpace ℝ I₀)}
    {π : EuclideanSpace ℝ I₀ → ι → ℝ} {W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ}
    (hreg : IsRegularMultinomialModel Θ π W) {θ₀ : EuclideanSpace ℝ I₀} (hθ₀ : θ₀ ∈ Θ) :
    (Finset.univ : Finset ι).Nonempty := by
  by_contra hemp; have hsum := hreg.sum_eq_one hθ₀
  rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum; exact zero_ne_one hsum

private lemma continuousOn_discreteDPD_comp {X : Type*} [TopologicalSpace X] {S : Set X}
    {β : ℝ} (hβ : 0 ≤ β) {f g : X → ι → ℝ}
    (hf_cont : ∀ j, ContinuousOn (fun x ↦ f x j) S)
    (hg_cont : ∀ j, ContinuousOn (fun x ↦ g x j) S)
    (hf_nn : ∀ x ∈ S, ∀ j, 0 ≤ f x j) (hg_pos : ∀ x ∈ S, ∀ j, 0 < g x j) :
    ContinuousOn (fun x ↦ discreteDPD β (f x) (g x)) S := by
  simp_rw [discreteDPD_def]
  exact continuousOn_finsetSum Finset.univ fun j _ ↦
    (continuousOn_scalarDPD hβ).comp ((hf_cont j).prodMk (hg_cont j))
      fun x hx ↦ ⟨hf_nn x hx j, hg_pos x hx j⟩

private lemma exists_isMinOn_and_tendsto_on_inter_closed
    {Θ F : Set (EuclideanSpace ℝ I₀)} {π : EuclideanSpace ℝ I₀ → ι → ℝ}
    {W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ} {θ₀ : EuclideanSpace ℝ I₀} {β : ℝ}
    (hreg : IsRegularMultinomialModel Θ π W) (hθ₀ : θ₀ ∈ Θ) (hF_closed : IsClosed F)
    (hθ₀F : θ₀ ∈ F) (hβ : 0 ≤ β) (θ_def : EuclideanSpace ℝ I₀) :
    (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ pHat : ι → ℝ, (∀ j, |pHat j - π θ₀ j| < δ₀) →
      (∀ j, 0 < pHat j) ∧
      ∃ θ ∈ Θ ∩ F, IsMinOn (fun θ' ↦ discreteDPD β pHat (π θ')) (Θ ∩ F) θ) ∧
    Tendsto (multinomialMDPDE (Θ ∩ F) θ_def β π) (𝓝 (π θ₀)) (𝓝 θ₀) := by
  have huniv := univ_nonempty_of_isRegular hreg hθ₀
  let μ₀ : ℝ := Finset.univ.inf' huniv (π θ₀)
  have hμ₀_pos : 0 < μ₀ := (Finset.lt_inf'_iff huniv).mpr fun j _ ↦ hreg.pos hθ₀ j
  have hμ₀_le (j : ι) : μ₀ ≤ π θ₀ j := Finset.inf'_le (π θ₀) (Finset.mem_univ j)
  obtain ⟨K₀, hK₀_comp, hK₀_sub, hK₀_coerc⟩ :=
    hreg.exists_compact_coercive (by positivity : 0 < μ₀ / 4)
  let K : Set (EuclideanSpace ℝ I₀) := K₀ ∪ {θ₀}
  have hK_comp : IsCompact K := hK₀_comp.union isCompact_singleton
  have hK_sub : K ⊆ Θ := union_subset hK₀_sub (singleton_subset_iff.mpr hθ₀)
  let I_u : Set ℝ := Icc (3 * μ₀ / 4) (1 + μ₀)
  have hhalf_cont : ContinuousOn (fun u : ℝ ↦ scalarDPD β u (u / 2)) I_u :=
    (continuousOn_scalarDPD hβ).comp (continuous_id.prodMk (continuous_id.div_const 2)).continuousOn
      fun u hu ↦ by
        have hu_pos : 0 < u := by linarith [hu.1]
        exact ⟨hu_pos.le, half_pos hu_pos⟩
  obtain ⟨u_min, hu_min_mem, hu_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨μ₀, by linarith, by linarith⟩ hhalf_cont
  let c_coerc : ℝ := scalarDPD β u_min (u_min / 2)
  have hc_coerc_pos : 0 < c_coerc :=
    (scalarDPD_ge_of_le_half hβ (by linarith [hu_min_mem.1])
      (half_pos (by linarith [hu_min_mem.1])) le_rfl).2
  have hout_bound {pHat : ι → ℝ} (hp : ∀ j, |pHat j - π θ₀ j| < μ₀ / 4)
      {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ) (hnotK : θ ∉ K) :
      c_coerc ≤ discreteDPD β pHat (π θ) := by
    obtain ⟨ℓ, hℓ⟩ := hK₀_coerc θ hθ fun hmem ↦ hnotK (mem_union_left _ hmem)
    have hp_pos (j : ι) : 0 < pHat j := by linarith [(abs_lt.mp (hp j)).1, hμ₀_le j]
    have hπ_le1 : π θ₀ ℓ ≤ 1 := hreg.sum_eq_one hθ₀ ▸
      Finset.single_le_sum (fun k _ ↦ (hreg.pos hθ₀ k).le) (Finset.mem_univ ℓ)
    have hp_mem : pHat ℓ ∈ I_u :=
      ⟨by linarith [(abs_lt.mp (hp ℓ)).1, hμ₀_le ℓ], by linarith [(abs_lt.mp (hp ℓ)).2, hπ_le1]⟩
    have hterm := (scalarDPD_ge_of_le_half hβ (hp_pos ℓ) (hreg.pos hθ ℓ)
      (by linarith [hℓ, (abs_lt.mp (hp ℓ)).1, hμ₀_le ℓ])).1
    rw [discreteDPD_def]
    exact ((hu_min hp_mem).trans hterm).trans
      (Finset.single_le_sum (fun j _ ↦ scalarDPD_nonneg hβ (hp_pos j).le (hreg.pos hθ j))
        (Finset.mem_univ ℓ))
  have hcont_at_θ₀ : ContinuousAt (fun p : ι → ℝ ↦ discreteDPD β p (π θ₀)) (π θ₀) := by
    have hopen : IsOpen {p : ι → ℝ | ∀ j, 0 < p j} := by
      rw [show {p : ι → ℝ | ∀ j, 0 < p j} = ⋂ j : ι, (fun p : ι → ℝ ↦ p j) ⁻¹' Ioi 0 by
        ext p; simp]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioi.preimage (continuous_apply j)
    have hcontOn : ContinuousOn (fun p : ι → ℝ ↦ discreteDPD β p (π θ₀))
        {p : ι → ℝ | ∀ j, 0 < p j} :=
      continuousOn_discreteDPD_comp hβ (fun j ↦ (continuous_apply j).continuousOn)
        (fun _ ↦ continuousOn_const) (fun p hp j ↦ (hp j).le) (fun _ _ ↦ hreg.pos hθ₀)
    exact hcontOn.continuousAt (hopen.mem_nhds (hreg.pos hθ₀))
  have hval_zero : discreteDPD β (π θ₀) (π θ₀) = 0 :=
    discreteDPD_self hβ fun j ↦ (hreg.pos hθ₀ j).le
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_at_θ₀ c_coerc hc_coerc_pos
  let δ₀ : ℝ := min (μ₀ / 4) δ₁
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) hδ₁_pos
  let KF : Set (EuclideanSpace ℝ I₀) := K ∩ F
  have hKF_comp : IsCompact KF := hK_comp.inter_right hF_closed
  have hθ₀_KF : θ₀ ∈ KF := ⟨mem_union_right _ (mem_singleton θ₀), hθ₀F⟩
  have hexist_and_mem {pHat : ι → ℝ} (hp : ∀ j, |pHat j - π θ₀ j| < δ₀) :
      (∀ j, 0 < pHat j) ∧
      (∃ θ ∈ Θ ∩ F, IsMinOn (fun θ' ↦ discreteDPD β pHat (π θ')) (Θ ∩ F) θ) ∧
      (∀ θ ∈ Θ ∩ F, IsMinOn (fun θ' ↦ discreteDPD β pHat (π θ')) (Θ ∩ F) θ → θ ∈ KF) := by
    have hp_μ : ∀ j, |pHat j - π θ₀ j| < μ₀ / 4 := fun j ↦ (hp j).trans_le (min_le_left _ _)
    have hp_pos : ∀ j, 0 < pHat j := fun j ↦ by linarith [(abs_lt.mp (hp_μ j)).1, hμ₀_le j]
    have hlt_c : discreteDPD β pHat (π θ₀) < c_coerc := by
      have h := hδ₁ ((dist_pi_lt_iff hδ₁_pos).mpr fun j ↦ by
        simpa only [Real.dist_eq] using (hp j).trans_le (min_le_right _ _))
      rwa [hval_zero, Real.dist_eq, sub_zero,
        abs_of_nonneg (discreteDPD_nonneg hβ (fun j ↦ (hp_pos j).le) (hreg.pos hθ₀))] at h
    have hobj_cont : ContinuousOn (fun θ' ↦ discreteDPD β pHat (π θ')) KF :=
      continuousOn_discreteDPD_comp hβ (fun _ ↦ continuousOn_const)
        (fun j ↦ (hreg.continuousOn_apply j).mono fun _ hθ' ↦ hK_sub hθ'.1)
        (fun _ _ j ↦ (hp_pos j).le) (fun _ hθ' ↦ hreg.pos (hK_sub hθ'.1))
    obtain ⟨θ_star, hθ_star_KF, hθ_star_min⟩ := hKF_comp.exists_isMinOn ⟨θ₀, hθ₀_KF⟩ hobj_cont
    refine ⟨hp_pos, ⟨θ_star, ⟨hK_sub hθ_star_KF.1, hθ_star_KF.2⟩, fun θ hθ ↦ by
      by_cases hmemK : θ ∈ K
      · exact hθ_star_min ⟨hmemK, hθ.2⟩
      · exact ((hθ_star_min hθ₀_KF).trans_lt hlt_c).le.trans (hout_bound hp_μ hθ.1 hmemK)⟩,
      fun θ hθ hmin ↦ ?_⟩
    refine ⟨?_, hθ.2⟩
    by_contra hnotK
    have hle : discreteDPD β pHat (π θ) ≤ discreteDPD β pHat (π θ₀) := hmin ⟨hθ₀, hθ₀F⟩
    linarith [hout_bound hp_μ hθ.1 hnotK]
  refine ⟨⟨δ₀, hδ₀_pos, fun pHat hp ↦ ⟨(hexist_and_mem hp).1, (hexist_and_mem hp).2.1⟩⟩, ?_⟩
  rw [Metric.tendsto_nhds]; intro r hr
  let Kr : Set (EuclideanSpace ℝ I₀) := KF ∩ (Metric.ball θ₀ r)ᶜ
  have hKr_comp : IsCompact Kr := hKF_comp.inter_right Metric.isOpen_ball.isClosed_compl
  by_cases hKr_ne : Kr.Nonempty
  · have hobj0_cont : ContinuousOn (fun θ' ↦ discreteDPD β (π θ₀) (π θ')) Kr :=
      continuousOn_discreteDPD_comp hβ (fun _ ↦ continuousOn_const)
        (fun j ↦ (hreg.continuousOn_apply j).mono fun _ hθ' ↦ hK_sub hθ'.1.1)
        (fun _ _ j ↦ (hreg.pos hθ₀ j).le) (fun _ hθ' ↦ hreg.pos (hK_sub hθ'.1.1))
    obtain ⟨θ_r, hθ_r_mem, hθ_r_min⟩ := hKr_comp.exists_isMinOn hKr_ne hobj0_cont
    let m_r : ℝ := discreteDPD β (π θ₀) (π θ_r)
    have hm_r_pos : 0 < m_r :=
      discreteDPD_pos_of_ne hβ (fun j ↦ (hreg.pos hθ₀ j).le) (hreg.pos (hK_sub hθ_r_mem.1.1))
        fun hπeq ↦ hθ_r_mem.2 (hreg.injOn hθ₀ (hK_sub hθ_r_mem.1.1) hπeq ▸ Metric.mem_ball_self hr)
    let B_p : Set (ι → ℝ) := Set.pi univ fun j ↦ Icc (π θ₀ j - μ₀ / 8) (π θ₀ j + μ₀ / 8)
    have hjoint_cont : ContinuousOn
        (fun pθ : (ι → ℝ) × EuclideanSpace ℝ I₀ ↦ discreteDPD β pθ.1 (π pθ.2)) (B_p ×ˢ Kr) :=
      continuousOn_discreteDPD_comp hβ
        (fun j ↦ ((continuous_apply j).comp continuous_fst).continuousOn)
        (fun j ↦ (hreg.continuousOn_apply j).comp continuous_snd.continuousOn
          fun _ hpθ ↦ hK_sub hpθ.2.1.1)
        (fun pθ hpθ j ↦ by linarith [(hpθ.1 j (mem_univ j)).1, hμ₀_le j])
        (fun _ hpθ ↦ hreg.pos (hK_sub hpθ.2.1.1))
    obtain ⟨δ_u, hδ_u_pos, hδ_u⟩ := Metric.uniformContinuousOn_iff.mp
      (((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod hKr_comp).uniformContinuousOn_of_continuous
        hjoint_cont) (m_r / 2) (half_pos hm_r_pos)
    obtain ⟨δ_c, hδ_c_pos, hδ_c⟩ :=
      Metric.continuousAt_iff.mp hcont_at_θ₀ (m_r / 2) (half_pos hm_r_pos)
    let δ_all : ℝ := min δ₀ (min (μ₀ / 8) (min δ_u δ_c))
    have hδ_all_pos : 0 < δ_all :=
      lt_min hδ₀_pos (lt_min (by positivity) (lt_min hδ_u_pos hδ_c_pos))
    filter_upwards [Metric.ball_mem_nhds (π θ₀) hδ_all_pos] with pHat hpHat
    have hp_coord (j : ι) : |pHat j - π θ₀ j| < δ_all :=
      Real.dist_eq (pHat j) (π θ₀ j) ▸ (dist_le_pi_dist pHat (π θ₀) j).trans_lt hpHat
    obtain ⟨hp_pos, hex, hmem_KF⟩ :=
      hexist_and_mem fun j ↦ (hp_coord j).trans_le (min_le_left _ _)
    obtain ⟨h_in_S, h_min⟩ := isMinOn_multinomialMDPDE_of_exists θ_def hex
    by_contra! hge_r; let θ_hat := multinomialMDPDE (Θ ∩ F) θ_def β π pHat
    have h_in_Kr : θ_hat ∈ Kr :=
      ⟨hmem_KF _ h_in_S h_min, fun hball ↦ not_lt_of_ge hge_r (Metric.mem_ball.mp hball)⟩
    have hp_Bp : pHat ∈ B_p := fun j _ ↦ by
      have hlt8 := (hp_coord j).trans_le ((min_le_right _ _).trans (min_le_left _ _))
      exact ⟨by linarith [(abs_lt.mp hlt8).1], by linarith [(abs_lt.mp hlt8).2]⟩
    have hclose : |discreteDPD β pHat (π θ_hat) - discreteDPD β (π θ₀) (π θ_hat)| < m_r / 2 := by
      simpa only [Real.dist_eq] using hδ_u (pHat, θ_hat) ⟨hp_Bp, h_in_Kr⟩ (π θ₀, θ_hat)
        ⟨fun j _ ↦ ⟨by linarith, by linarith⟩, h_in_Kr⟩ (by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact (Metric.mem_ball.mp hpHat).trans_le
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hval_lt : discreteDPD β pHat (π θ₀) < m_r / 2 := by
      have h := hδ_c ((Metric.mem_ball.mp hpHat).trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      rwa [hval_zero, Real.dist_eq, sub_zero,
        abs_of_nonneg (discreteDPD_nonneg hβ (fun j ↦ (hp_pos j).le) (hreg.pos hθ₀))] at h
    have hmr_le : m_r ≤ discreteDPD β (π θ₀) (π θ_hat) := hθ_r_min h_in_Kr
    have hmin_le : discreteDPD β pHat (π θ_hat) ≤ discreteDPD β pHat (π θ₀) := h_min ⟨hθ₀, hθ₀F⟩
    linarith [(abs_lt.mp hclose).1]
  · rw [Set.not_nonempty_iff_eq_empty] at hKr_ne
    filter_upwards [Metric.ball_mem_nhds (π θ₀) hδ₀_pos] with pHat hpHat
    obtain ⟨_, hex, hmem_KF⟩ := hexist_and_mem fun j ↦
      Real.dist_eq (pHat j) (π θ₀ j) ▸ (dist_le_pi_dist pHat (π θ₀) j).trans_lt hpHat
    obtain ⟨h_in_S, h_min⟩ := isMinOn_multinomialMDPDE_of_exists θ_def hex
    by_contra! hge_r
    have h_in_Kr : multinomialMDPDE (Θ ∩ F) θ_def β π pHat ∈ Kr :=
      ⟨hmem_KF _ h_in_S h_min, fun hball ↦ not_lt_of_ge hge_r (Metric.mem_ball.mp hball)⟩
    rw [hKr_ne] at h_in_Kr; exact h_in_Kr

/-- **Deterministic neighborhood existence and continuity of the unconstrained MDPDE**. -/
theorem exists_isMinOn_and_tendsto_multinomialMDPDE
    {Θ : Set (EuclideanSpace ℝ I₀)} {π : EuclideanSpace ℝ I₀ → ι → ℝ}
    {W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ} {θ₀ : EuclideanSpace ℝ I₀} {β : ℝ}
    (hreg : IsRegularMultinomialModel Θ π W) (hθ₀ : θ₀ ∈ Θ) (hβ : 0 ≤ β)
    (θ_def : EuclideanSpace ℝ I₀) :
    (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ pHat : ι → ℝ, (∀ j, |pHat j - π θ₀ j| < δ₀) →
      ∃ θ ∈ Θ, IsMinOn (fun θ' ↦ discreteDPD β pHat (π θ')) Θ θ) ∧
    Tendsto (multinomialMDPDE Θ θ_def β π) (𝓝 (π θ₀)) (𝓝 θ₀) := by
  have h := exists_isMinOn_and_tendsto_on_inter_closed hreg hθ₀ isClosed_univ (mem_univ θ₀) hβ θ_def
  rw [inter_univ] at h
  exact ⟨⟨h.1.choose, h.1.choose_spec.1, fun pHat hp ↦ (h.1.choose_spec.2 pHat hp).2⟩, h.2⟩

/-- **Deterministic neighborhood existence and continuity of the linearly restricted MDPDE**. -/
theorem exists_isMinOn_and_tendsto_multinomialRestrictedMDPDE
    {Θ : Set (EuclideanSpace ℝ I₀)} {π : EuclideanSpace ℝ I₀ → ι → ℝ}
    {W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ} {θ₀ m : EuclideanSpace ℝ I₀} {d β : ℝ}
    (hreg : IsRegularMultinomialModel Θ π W) (hθ₀ : θ₀ ∈ Θ) (hnull : ⟪m, θ₀⟫ - d = 0)
    (hβ : 0 ≤ β) (θ_def : EuclideanSpace ℝ I₀) :
    (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ pHat : ι → ℝ, (∀ j, |pHat j - π θ₀ j| < δ₀) →
      ∃ θ ∈ multinomialRestrictedSet Θ m d,
        IsMinOn (fun θ' ↦ discreteDPD β pHat (π θ')) (multinomialRestrictedSet Θ m d) θ) ∧
    Tendsto (multinomialRestrictedMDPDE Θ θ_def β m d π) (𝓝 (π θ₀)) (𝓝 θ₀) := by
  have hclosed : IsClosed {θ : EuclideanSpace ℝ I₀ | ⟪m, θ⟫ - d = 0} :=
    isClosed_eq ((continuous_const.inner continuous_id).sub continuous_const) continuous_const
  have h := exists_isMinOn_and_tendsto_on_inter_closed hreg hθ₀ hclosed hnull hβ θ_def
  rw [show Θ ∩ {θ : EuclideanSpace ℝ I₀ | ⟪m, θ⟫ - d = 0} = multinomialRestrictedSet Θ m d by
    ext θ; simp [multinomialRestrictedSet_def]] at h
  exact ⟨⟨h.1.choose, h.1.choose_spec.1, fun pHat hp ↦ (h.1.choose_spec.2 pHat hp).2⟩, h.2⟩

private lemma multinomialMDPDE_self_on_subset {Θ S : Set (EuclideanSpace ℝ I₀)}
    {π : EuclideanSpace ℝ I₀ → ι → ℝ} {W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ}
    {θ₀ : EuclideanSpace ℝ I₀} {β : ℝ} (hreg : IsRegularMultinomialModel Θ π W)
    (hS : S ⊆ Θ) (hθ₀S : θ₀ ∈ S) (hβ : 0 ≤ β) (θ_def : EuclideanSpace ℝ I₀) :
    multinomialMDPDE S θ_def β π (π θ₀) = θ₀ := by
  have hself := discreteDPD_self hβ fun j ↦ (hreg.pos (hS hθ₀S) j).le
  obtain ⟨hmem, hmin⟩ := isMinOn_multinomialMDPDE_of_exists θ_def
    ⟨θ₀, hθ₀S, fun θ hθ ↦ by
      change discreteDPD β (π θ₀) (π θ₀) ≤ discreteDPD β (π θ₀) (π θ)
      rw [hself]
      exact discreteDPD_nonneg hβ (fun j ↦ (hreg.pos (hS hθ₀S) j).le) (hreg.pos (hS hθ))⟩
  have hπ_eq := (discreteDPD_eq_zero_iff hβ (fun j ↦ (hreg.pos (hS hθ₀S) j).le)
    (hreg.pos (hS hmem))).mp (le_antisymm (hself ▸ hmin hθ₀S)
      (discreteDPD_nonneg hβ (fun j ↦ (hreg.pos (hS hθ₀S) j).le) (hreg.pos (hS hmem))))
  exact hreg.injOn (hS hmem) (hS hθ₀S) hπ_eq.symm

/-- Fisher consistency of the unconstrained MDPDE: `multinomialMDPDE Θ θ_def β π (π θ₀) = θ₀`. -/
theorem multinomialMDPDE_self {Θ : Set (EuclideanSpace ℝ I₀)} {π : EuclideanSpace ℝ I₀ → ι → ℝ}
    {W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ} {θ₀ : EuclideanSpace ℝ I₀} {β : ℝ}
    (hreg : IsRegularMultinomialModel Θ π W) (hθ₀ : θ₀ ∈ Θ) (hβ : 0 ≤ β)
    (θ_def : EuclideanSpace ℝ I₀) : multinomialMDPDE Θ θ_def β π (π θ₀) = θ₀ :=
  multinomialMDPDE_self_on_subset hreg Subset.rfl hθ₀ hβ θ_def

/-- Fisher consistency of the restricted MDPDE: when `θ₀ ∈ Θ` satisfies `⟪m, θ₀⟫ - d = 0`,
`multinomialRestrictedMDPDE Θ θ_def β m d π (π θ₀) = θ₀`. -/
theorem multinomialRestrictedMDPDE_self {Θ : Set (EuclideanSpace ℝ I₀)}
    {π : EuclideanSpace ℝ I₀ → ι → ℝ} {W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ}
    {θ₀ m : EuclideanSpace ℝ I₀} {d β : ℝ} (hreg : IsRegularMultinomialModel Θ π W)
    (hθ₀ : θ₀ ∈ Θ) (hnull : ⟪m, θ₀⟫ - d = 0) (hβ : 0 ≤ β) (θ_def : EuclideanSpace ℝ I₀) :
    multinomialRestrictedMDPDE Θ θ_def β m d π (π θ₀) = θ₀ :=
  multinomialMDPDE_self_on_subset hreg (S := multinomialRestrictedSet Θ m d)
    (fun _ h ↦ h.1) ⟨hθ₀, hnull⟩ hβ θ_def

/-- Fréchet derivative of `θ' ↦ discreteDPD β pHat (π θ')` at `θ ∈ Θ`. -/
theorem hasFDerivAt_discreteDPD_model {Θ : Set (EuclideanSpace ℝ I₀)}
    {π : EuclideanSpace ℝ I₀ → ι → ℝ} {W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ}
    {θ : EuclideanSpace ℝ I₀} {β : ℝ} {pHat : ι → ℝ}
    (hreg : IsRegularMultinomialModel Θ π W) (hθ : θ ∈ Θ) (hβ : 0 ≤ β)
    (hpHat : ∀ j, 0 ≤ pHat j) :
    HasFDerivAt (fun θ' ↦ discreteDPD β pHat (π θ'))
      ((-(1 + β)) • innerSL ℝ (dpdScoreVec β (π θ) (W θ) pHat)) θ := by
  have hterm (j : ι) : HasFDerivAt (fun θ' ↦ scalarDPD β (pHat j) (π θ' j))
      ((-(1 + β) * (π θ j) ^ (β - 1) * (pHat j - π θ j)) •
        ((EuclideanSpace.proj (𝕜 := ℝ) j).comp
          (LinearMap.toContinuousLinearMap (W θ).toEuclideanLin))) θ := by
    simpa only [Function.comp_def] using
      (hasDerivAt_scalarDPD_right hβ (hpHat j) (hreg.pos hθ j)).comp_hasFDerivAt θ
        (hreg.hasFDerivAt_apply hθ j)
  have hsum : HasFDerivAt (fun θ' ↦ ∑ j : ι, scalarDPD β (pHat j) (π θ' j))
      (∑ j : ι, (-(1 + β) * (π θ j) ^ (β - 1) * (pHat j - π θ j)) •
        ((EuclideanSpace.proj (𝕜 := ℝ) j).comp
          (LinearMap.toContinuousLinearMap (W θ).toEuclideanLin))) θ :=
    HasFDerivAt.fun_sum fun j _ ↦ hterm j
  have hlin : (∑ j : ι, (-(1 + β) * (π θ j) ^ (β - 1) * (pHat j - π θ j)) •
        ((EuclideanSpace.proj (𝕜 := ℝ) j).comp
          (LinearMap.toContinuousLinearMap (W θ).toEuclideanLin))) =
      (-(1 + β)) • innerSL ℝ (dpdScoreVec β (π θ) (W θ) pHat) := by
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      dpdScoreVec_apply]
    calc ∑ j : ι, -(1 + β) * (π θ j) ^ (β - 1) * (pHat j - π θ j) * ∑ r : I₀, W θ j r * v r
        = ∑ j : ι, ∑ r : I₀,
            (-(1 + β)) * (v r * (W θ j r * ((π θ j) ^ (β - 1) * (pHat j - π θ j)))) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ r : I₀, ∑ j : ι,
            (-(1 + β)) * (v r * (W θ j r * ((π θ j) ^ (β - 1) * (pHat j - π θ j)))) :=
          Finset.sum_comm
      _ = -(1 + β) * ∑ r : I₀, v r *
            ∑ j : ι, W θ j r * ((π θ j) ^ (β - 1) * (pHat j - π θ j)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]
  rwa [show (fun θ' ↦ ∑ j : ι, scalarDPD β (pHat j) (π θ' j)) =
    fun θ' ↦ discreteDPD β pHat (π θ') from funext fun _ ↦ (discreteDPD_def _ _ _).symm, hlin]
    at hsum

/-- **Unconstrained Fermat stationarity**: any minimizer `θ ∈ Θ` of `discreteDPD β pHat (π ·)` on
`Θ` satisfies `dpdScoreVec β (π θ) (W θ) pHat = 0`. -/
theorem dpdScoreVec_eq_zero_of_isMinOn {Θ : Set (EuclideanSpace ℝ I₀)}
    {π : EuclideanSpace ℝ I₀ → ι → ℝ} {W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ}
    {θ : EuclideanSpace ℝ I₀} {β : ℝ} {pHat : ι → ℝ}
    (hreg : IsRegularMultinomialModel Θ π W) (hθ : θ ∈ Θ) (hβ : 0 ≤ β)
    (hpHat : ∀ j, 0 ≤ pHat j) (hmin : IsMinOn (fun θ' ↦ discreteDPD β pHat (π θ')) Θ θ) :
    dpdScoreVec β (π θ) (W θ) pHat = 0 := by
  have hfderiv := (hasFDerivAt_discreteDPD_model hreg hθ hβ hpHat).fderiv
  rw [(hmin.isLocalMin (hreg.isOpen.mem_nhds hθ)).fderiv_eq_zero] at hfderiv
  let u := dpdScoreVec β (π θ) (W θ) pHat
  have heval := congr_arg (fun L : EuclideanSpace ℝ I₀ →L[ℝ] ℝ ↦ L u) hfderiv.symm
  simp only [smul_apply, innerSL_apply_apply, zero_apply, smul_eq_mul] at heval
  have hinner0 : ⟪u, u⟫ = 0 := (mul_eq_zero.mp heval).resolve_left (by linarith)
  rw [real_inner_self_eq_norm_sq] at hinner0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hinner0)

end DeterministicExistenceAndFermat

section DeterministicKKTAndLinearization

variable {ι I₀ : Type*} [Fintype ι] [DecidableEq ι] [Fintype I₀] [DecidableEq I₀]

/-- **Linearly constrained KKT Lagrange multiplier theorem**: if
`θ ∈ multinomialRestrictedSet Θ m d` minimizes `discreteDPD β pHat (π ·)` on
`multinomialRestrictedSet Θ m d` (`m ≠ 0`, `0 ≤ β`, `pHat ≥ 0`), then there exists a unique
Lagrange multiplier `lam : ℝ` satisfying `dpdScoreVec β (π θ) (W θ) pHat + lam • m = 0`, given
explicitly by
`lam = -⟪dpdConstraintQ (dpdInfoMatrix β (π θ) (W θ)) m, dpdScoreVec β (π θ) (W θ) pHat⟫`. -/
theorem existsUnique_kkt_of_isMinOn_multinomialRestrictedSet
    {Θ : Set (EuclideanSpace ℝ I₀)} {π : EuclideanSpace ℝ I₀ → ι → ℝ}
    {W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ} {θ m : EuclideanSpace ℝ I₀} {d β : ℝ}
    {pHat : ι → ℝ} (hreg : IsRegularMultinomialModel Θ π W)
    (hθ : θ ∈ multinomialRestrictedSet Θ m d) (hm : m ≠ 0) (hβ : 0 ≤ β)
    (hpHat : ∀ j, 0 ≤ pHat j)
    (hmin : IsMinOn (fun θ' ↦ discreteDPD β pHat (π θ')) (multinomialRestrictedSet Θ m d) θ) :
    (∃! lam : ℝ, dpdScoreVec β (π θ) (W θ) pHat + lam • m = 0) ∧
      dpdScoreVec β (π θ) (W θ) pHat +
        (-⟪dpdConstraintQ (dpdInfoMatrix β (π θ) (W θ)) m,
          dpdScoreVec β (π θ) (W θ) pHat⟫) • m = 0 := by
  obtain ⟨hθ_in, hθ_eq⟩ := mem_multinomialRestrictedSet_iff.mp hθ
  let U := dpdScoreVec β (π θ) (W θ) pHat
  have horth_ker (v : EuclideanSpace ℝ I₀) (hv : ⟪m, v⟫ = 0) : ⟪U, v⟫ = 0 := by
    let γ : ℝ → EuclideanSpace ℝ I₀ := fun t ↦ θ + t • v
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hγ0 : γ 0 = θ := by simp [γ]
    have hnhds : γ ⁻¹' Θ ∈ 𝓝 (0 : ℝ) :=
      hγ_cont.continuousAt (x := 0) (hγ0 ▸ hreg.isOpen.mem_nhds hθ_in)
    have hloc : IsLocalMin (fun t : ℝ ↦ discreteDPD β pHat (π (γ t))) 0 := by
      filter_upwards [hnhds] with t ht
      change discreteDPD β pHat (π (γ 0)) ≤ discreteDPD β pHat (π (γ t))
      rw [hγ0]; exact hmin ⟨ht, by dsimp [γ]; rw [inner_add_right, real_inner_smul_right, hv,
        mul_zero, add_zero, hθ_eq]⟩
    have hγ_deriv : HasDerivAt γ v 0 := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      exact (Asymptotics.isLittleO_zero _ _).congr_left fun t ↦ by simp [γ]
    have hf := hasFDerivAt_discreteDPD_model hreg hθ_in hβ hpHat
    rw [← hγ0] at hf
    have hcomp : HasDerivAt (fun t : ℝ ↦ discreteDPD β pHat (π (γ t)))
        (((-(1 + β)) • innerSL ℝ (dpdScoreVec β (π (γ 0)) (W (γ 0)) pHat)) v) 0 :=
      hf.comp_hasDerivAt (0 : ℝ) hγ_deriv
    have hderiv0 := hloc.deriv_eq_zero
    rw [hcomp.deriv, hγ0] at hderiv0
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul] at hderiv0
    exact (mul_eq_zero.mp hderiv0).resolve_left (by linarith)
  have hm_sq_pos : 0 < ‖m‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hm)
  let lam₀ : ℝ := -(‖m‖ ^ 2)⁻¹ * ⟪m, U⟫
  let v₀ : EuclideanSpace ℝ I₀ := U + lam₀ • m
  have hv₀_ker : ⟪m, v₀⟫ = 0 := by
    dsimp only [v₀, lam₀]
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hm_sq_pos.ne']; ring
  have hv₀_zero : U + lam₀ • m = 0 := by
    have hnorm : ‖v₀‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      calc ⟪v₀, v₀⟫ = ⟪U, v₀⟫ + lam₀ * ⟪m, v₀⟫ := by
            change ⟪U + lam₀ • m, v₀⟫ = _; rw [inner_add_left, real_inner_smul_left]
        _ = 0 := by rw [horth_ker v₀ hv₀_ker, hv₀_ker, mul_zero, add_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  have huniq : ∀ lam : ℝ, U + lam • m = 0 → lam = lam₀ := fun lam hlam ↦ by
    have hdiff : (lam - lam₀) • m = 0 := by
      rw [sub_smul]
      calc lam • m - lam₀ • m = (U + lam • m) - (U + lam₀ • m) := by abel
        _ = 0 := by rw [hlam, hv₀_zero, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hm)
  have hQ_one : ⟪dpdConstraintQ (dpdInfoMatrix β (π θ) (W θ)) m, m⟫ = 1 := by
    rw [real_inner_comm]; exact inner_dpdConstraintQ_eq_one (hreg.posDef_dpdInfoMatrix β hθ_in) hm
  have hlamQ : lam₀ = -⟪dpdConstraintQ (dpdInfoMatrix β (π θ) (W θ)) m, U⟫ := by
    have h0 : ⟪dpdConstraintQ (dpdInfoMatrix β (π θ) (W θ)) m, U + lam₀ • m⟫ = 0 := by
      rw [hv₀_zero, inner_zero_right]
    rw [inner_add_right, real_inner_smul_right, hQ_one, mul_one] at h0; linarith
  exact ⟨⟨lam₀, hv₀_zero, huniq⟩, hlamQ ▸ hv₀_zero⟩

/-- **Deterministic first-order score linearization (`C¹`-only)** around `(θ₀, π θ₀)`. -/
theorem exists_norm_dpdScoreVec_linearization_le
    {Θ : Set (EuclideanSpace ℝ I₀)} {π : EuclideanSpace ℝ I₀ → ι → ℝ}
    {W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hreg : IsRegularMultinomialModel Θ π W) (hθ₀ : θ₀ ∈ Θ) (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ θ : EuclideanSpace ℝ I₀, ‖θ - θ₀‖ < δ →
      θ ∈ Θ ∧ ∀ pHat : ι → ℝ,
        ‖dpdScoreVec β (π θ) (W θ) pHat -
          (dpdScoreVec β (π θ₀) (W θ₀) pHat -
            (dpdInfoMatrix β (π θ₀) (W θ₀)).toEuclideanLin (θ - θ₀))‖ ≤
          ε * (‖WithLp.toLp 2 pHat - WithLp.toLp 2 (π θ₀)‖ + ‖θ - θ₀‖) := by
  let A : EuclideanSpace ℝ I₀ → Matrix I₀ ι ℝ :=
    fun θ ↦ (W θ).transpose * Matrix.diagonal (fun j ↦ (π θ j) ^ (β - 1))
  let L : EuclideanSpace ℝ I₀ → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ I₀) :=
    fun θ ↦ LinearMap.toContinuousLinearMap (A θ).toEuclideanLin
  let W₀_clm : EuclideanSpace ℝ I₀ →L[ℝ] EuclideanSpace ℝ ι :=
    LinearMap.toContinuousLinearMap (W θ₀).toEuclideanLin
  have hL_cont : ContinuousAt L θ₀ := by
    have hA_cont (r : I₀) (j : ι) : ContinuousAt (fun θ ↦ A θ r j) θ₀ := by
      rw [show (fun θ ↦ A θ r j) = fun θ ↦ W θ j r * (π θ j) ^ (β - 1) by
        ext θ; simp [A, Matrix.mul_diagonal]]
      exact ((hreg.continuousOn_deriv j r).continuousAt (hreg.isOpen.mem_nhds hθ₀)).mul
        ((hreg.continuousAt_apply hθ₀ j).rpow_const (Or.inl (hreg.pos hθ₀ j).ne'))
    rw [show L = fun θ ↦ ∑ r : I₀, ∑ j : ι, A θ r j •
        ((EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (EuclideanSpace.single r (1 : ℝ))) by
      ext θ v r'; simp [L, A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]]
    exact tendsto_finsetSum _ fun r _ ↦ tendsto_finsetSum _ fun j _ ↦
      (hA_cont r j).smul continuousAt_const
  obtain ⟨δ_Θ, hδ_Θ_pos, hball_Θ⟩ := Metric.isOpen_iff.mp hreg.isOpen θ₀ hθ₀
  let C_W : ℝ := ‖W₀_clm‖ + 1; let C_L0 : ℝ := ‖L θ₀‖ + 1
  have hCW_pos : 0 < C_W := by positivity
  have hCL0_pos : 0 < C_L0 := by positivity
  obtain ⟨δ_L, hδ_L_pos, hδ_L⟩ :=
    Metric.continuousAt_iff.mp hL_cont (min ε (ε / (2 * C_W))) (lt_min hε (by positivity))
  obtain ⟨δ_f, hδ_f_pos, hδ_f⟩ := Metric.eventually_nhds_iff.mp
    ((hreg.hasFDerivAt_toLp hθ₀).isLittleO.bound (by positivity : 0 < min 1 (ε / (2 * C_L0))))
  refine ⟨min δ_Θ (min δ_L δ_f), lt_min hδ_Θ_pos (lt_min hδ_L_pos hδ_f_pos), fun θ hθ_dist ↦ ?_⟩
  refine ⟨hball_Θ (by rw [Metric.mem_ball, dist_eq_norm]; exact hθ_dist.trans_le (min_le_left _ _)),
    fun pHat ↦ ?_⟩
  have hnorm_L : ‖L θ - L θ₀‖ < min ε (ε / (2 * C_W)) := by
    simpa only [dist_eq_norm] using hδ_L
      (by rw [dist_eq_norm]; exact hθ_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have h_f_bound := hδ_f
    (by rw [dist_eq_norm]; exact hθ_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  let Δp : EuclideanSpace ℝ ι := WithLp.toLp 2 pHat - WithLp.toLp 2 (π θ₀)
  let Δπ : EuclideanSpace ℝ ι := WithLp.toLp 2 (π θ) - WithLp.toLp 2 (π θ₀)
  let Rπ : EuclideanSpace ℝ ι := Δπ - W₀_clm (θ - θ₀)
  have hJ_apply : (dpdInfoMatrix β (π θ₀) (W θ₀)).toEuclideanLin (θ - θ₀) =
      L θ₀ (W₀_clm (θ - θ₀)) := by
    ext r
    simp only [dpdInfoMatrix_def, L, A, W₀_clm, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hdecomp : dpdScoreVec β (π θ) (W θ) pHat -
      (dpdScoreVec β (π θ₀) (W θ₀) pHat -
        (dpdInfoMatrix β (π θ₀) (W θ₀)).toEuclideanLin (θ - θ₀)) =
      (L θ - L θ₀) Δp - (L θ - L θ₀) Δπ - L θ₀ Rπ := by
    rw [dpdScoreVec_eq_toEuclideanLin_sub, dpdScoreVec_eq_toEuclideanLin_sub, hJ_apply]
    change L θ (WithLp.toLp 2 pHat - WithLp.toLp 2 (π θ)) - (L θ₀ Δp - L θ₀ (W₀_clm (θ - θ₀))) = _
    rw [show WithLp.toLp 2 pHat - WithLp.toLp 2 (π θ) = Δp - Δπ by simp [Δp, Δπ], map_sub]
    simp only [Rπ, sub_apply, map_sub]; abel
  have hΔπ_le : ‖Δπ‖ ≤ C_W * ‖θ - θ₀‖ := by
    have hR1 := h_f_bound.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
    rw [show Δπ = W₀_clm (θ - θ₀) + Rπ by simp [Rπ]]
    exact ((norm_add_le _ _).trans (add_le_add (W₀_clm.le_opNorm _) hR1)).trans_eq
      (by dsimp [C_W]; ring)
  have h1 := ((L θ - L θ₀).le_opNorm Δp).trans
    (mul_le_mul_of_nonneg_right (hnorm_L.le.trans (min_le_left _ _)) (norm_nonneg _))
  have h2 : ‖(L θ - L θ₀) Δπ‖ ≤ (ε / 2) * ‖θ - θ₀‖ := ((L θ - L θ₀).le_opNorm Δπ).trans
    ((mul_le_mul (hnorm_L.le.trans (min_le_right _ _)) hΔπ_le (norm_nonneg _)
      (by positivity)).trans_eq (by field_simp [hCW_pos.ne']))
  have h3 : ‖L θ₀ Rπ‖ ≤ (ε / 2) * ‖θ - θ₀‖ := ((L θ₀).le_opNorm Rπ).trans <|
    (mul_le_mul (by dsimp [C_L0]; linarith) (h_f_bound.trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)))
      (norm_nonneg _) hCL0_pos.le).trans_eq (by field_simp [hCL0_pos.ne'])
  rw [hdecomp]
  exact ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add h1 h2) h3).trans_eq (by ring))

end DeterministicKKTAndLinearization

/-! ### 3. Deterministic Master Expansions and Exact Gâteaux Influence Functions -/

section InfluenceFunctions

variable {ι I₀ : Type*} [Fintype ι] [DecidableEq ι] [Fintype I₀] [DecidableEq I₀]

/-- Population unconstrained DPD influence-function vector `J_β(θ₀)⁻¹ U_β(θ₀; Δ)`. -/
noncomputable def dpdUnconstrainedIF (β : ℝ) (π₀ : ι → ℝ) (W₀ : Matrix ι I₀ ℝ) (Δ : ι → ℝ) :
    EuclideanSpace ℝ I₀ :=
  (dpdInfoMatrix β π₀ W₀)⁻¹.toEuclideanLin (dpdScoreVec β π₀ W₀ Δ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.dpdUnconstrainedIF`. -/
theorem dpdUnconstrainedIF_def (β : ℝ) (π₀ : ι → ℝ) (W₀ : Matrix ι I₀ ℝ) (Δ : ι → ℝ) :
    dpdUnconstrainedIF β π₀ W₀ Δ =
      (dpdInfoMatrix β π₀ W₀)⁻¹.toEuclideanLin (dpdScoreVec β π₀ W₀ Δ) := by rfl

/-- Coordinate evaluation of `PaperLib.ProbabilityTheory.dpdUnconstrainedIF`. -/
@[simp, grind =]
theorem dpdUnconstrainedIF_apply (β : ℝ) (π₀ : ι → ℝ) (W₀ : Matrix ι I₀ ℝ) (Δ : ι → ℝ) (r : I₀) :
    dpdUnconstrainedIF β π₀ W₀ Δ r =
      ((dpdInfoMatrix β π₀ W₀)⁻¹.mulVec (dpdScoreVec β π₀ W₀ Δ).ofLp) r := by rfl

/-- Population linearly restricted DPD influence-function vector `P_β(θ₀) U_β(θ₀; Δ)`
(Ghosh, 2015). -/
noncomputable def dpdRestrictedIF (β : ℝ) (π₀ : ι → ℝ) (W₀ : Matrix ι I₀ ℝ)
    (m : EuclideanSpace ℝ I₀) (Δ : ι → ℝ) : EuclideanSpace ℝ I₀ :=
  (dpdConstraintP (dpdInfoMatrix β π₀ W₀) m).toEuclideanLin (dpdScoreVec β π₀ W₀ Δ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.dpdRestrictedIF`. -/
theorem dpdRestrictedIF_def (β : ℝ) (π₀ : ι → ℝ) (W₀ : Matrix ι I₀ ℝ)
    (m : EuclideanSpace ℝ I₀) (Δ : ι → ℝ) :
    dpdRestrictedIF β π₀ W₀ m Δ =
      (dpdConstraintP (dpdInfoMatrix β π₀ W₀) m).toEuclideanLin (dpdScoreVec β π₀ W₀ Δ) := by rfl

/-- Coordinate evaluation of `PaperLib.ProbabilityTheory.dpdRestrictedIF`. -/
@[simp, grind =]
theorem dpdRestrictedIF_apply (β : ℝ) (π₀ : ι → ℝ) (W₀ : Matrix ι I₀ ℝ)
    (m : EuclideanSpace ℝ I₀) (Δ : ι → ℝ) (r : I₀) :
    dpdRestrictedIF β π₀ W₀ m Δ r =
      ((dpdConstraintP (dpdInfoMatrix β π₀ W₀) m).mulVec (dpdScoreVec β π₀ W₀ Δ).ofLp) r := by rfl

/-- The restricted influence function satisfies `⟪m, dpdRestrictedIF β π₀ W₀ m Δ⟫ = 0`. -/
theorem inner_dpdRestrictedIF_eq_zero {β : ℝ} {π₀ : ι → ℝ} {W₀ : Matrix ι I₀ ℝ}
    (hJ : (dpdInfoMatrix β π₀ W₀).PosDef) (m : EuclideanSpace ℝ I₀) (Δ : ι → ℝ) :
    ⟪m, dpdRestrictedIF β π₀ W₀ m Δ⟫ = 0 :=
  dpdRestrictedIF_def β π₀ W₀ m Δ ▸ inner_left_dpdConstraintP_toEuclideanLin hJ m _

/-- Unified deterministic `o(‖pHat - π θ₀‖)` local linear expansion for any estimator `θ_est`
matching a linear fixed-point relation `θ_est pHat - θ₀ = M_clm (U₀ + E)` with `‖θ_est - θ₀‖`
controlled locally by `htend` and `E` controlled by `exists_norm_dpdScoreVec_linearization_le`. -/
private lemma exists_norm_sub_linear_of_linearization_fixed_point
    {Θ : Set (EuclideanSpace ℝ I₀)} {π : EuclideanSpace ℝ I₀ → ι → ℝ}
    {W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ} {θ₀ : EuclideanSpace ℝ I₀} {β : ℝ}
    (hreg : IsRegularMultinomialModel Θ π W) (hθ₀ : θ₀ ∈ Θ)
    {M : Matrix I₀ I₀ ℝ} {θ_est : (ι → ℝ) → EuclideanSpace ℝ I₀}
    (htend : Tendsto θ_est (𝓝 (π θ₀)) (𝓝 θ₀))
    (hfixed : ∃ δ_fix : ℝ, 0 < δ_fix ∧ ∀ pHat : ι → ℝ,
      (∀ j, |pHat j - π θ₀ j| < δ_fix) →
        θ_est pHat - θ₀ = M.toEuclideanLin (dpdScoreVec β (π (θ_est pHat)) (W (θ_est pHat)) pHat
          + (dpdInfoMatrix β (π θ₀) (W θ₀)).toEuclideanLin (θ_est pHat - θ₀)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (L_rate : ℝ) (δ : ℝ), 0 < δ ∧ ∀ pHat : ι → ℝ,
      ‖WithLp.toLp 2 pHat - WithLp.toLp 2 (π θ₀)‖ < δ →
        ‖θ_est pHat - θ₀‖ ≤ L_rate * ‖WithLp.toLp 2 pHat - WithLp.toLp 2 (π θ₀)‖ ∧
        ‖(θ_est pHat - θ₀) - M.toEuclideanLin (dpdScoreVec β (π θ₀) (W θ₀) pHat)‖ ≤
          ε * ‖WithLp.toLp 2 pHat - WithLp.toLp 2 (π θ₀)‖ := by
  let M_clm : EuclideanSpace ℝ I₀ →L[ℝ] EuclideanSpace ℝ I₀ :=
    LinearMap.toContinuousLinearMap M.toEuclideanLin
  let A₀_clm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ I₀ := LinearMap.toContinuousLinearMap
    ((W θ₀).transpose * Matrix.diagonal (fun j ↦ (π θ₀ j) ^ (β - 1))).toEuclideanLin
  let C_M : ℝ := ‖M_clm‖ + 1; let C₂ : ℝ := ‖A₀_clm‖ + 1
  have hCM_pos : 0 < C_M := by positivity
  let L_rate : ℝ := 2 * C_M * C₂ + 1
  have h1L_pos : 0 < 1 + L_rate := by dsimp [L_rate]; positivity
  obtain ⟨δ_fix, hδ_fix_pos, hfix⟩ := hfixed
  obtain ⟨δ_lin1, hδ_lin1_pos, hlin1⟩ :=
    exists_norm_dpdScoreVec_linearization_le hreg hθ₀ β (by positivity : 0 < 1 / (2 * C_M))
  obtain ⟨δ_lin2, hδ_lin2_pos, hlin2⟩ :=
    exists_norm_dpdScoreVec_linearization_le hreg hθ₀ β (div_pos hε (mul_pos hCM_pos h1L_pos))
  obtain ⟨δ_cont, hδ_cont_pos, hδ_cont⟩ :=
    Metric.tendsto_nhds_nhds.mp htend (min δ_lin1 δ_lin2) (lt_min hδ_lin1_pos hδ_lin2_pos)
  refine ⟨L_rate, min δ_fix δ_cont, lt_min hδ_fix_pos hδ_cont_pos, fun pHat hpHat ↦ ?_⟩
  let Δp : EuclideanSpace ℝ ι := WithLp.toLp 2 pHat - WithLp.toLp 2 (π θ₀)
  have hcoord (j : ι) : |pHat j - π θ₀ j| < min δ_fix δ_cont := by
    have hle : |pHat j - π θ₀ j| ≤ ‖Δp‖ := by
      simpa only [Δp, PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le Δp j
    exact hle.trans_lt hpHat
  have hθ_close : ‖θ_est pHat - θ₀‖ < min δ_lin1 δ_lin2 := by
    simpa only [dist_eq_norm] using hδ_cont ((dist_pi_lt_iff hδ_cont_pos).mpr fun j ↦ by
      simpa only [Real.dist_eq] using (hcoord j).trans_le (min_le_right _ _))
  let U₀ := dpdScoreVec β (π θ₀) (W θ₀) pHat
  let E := dpdScoreVec β (π (θ_est pHat)) (W (θ_est pHat)) pHat -
    (U₀ - (dpdInfoMatrix β (π θ₀) (W θ₀)).toEuclideanLin (θ_est pHat - θ₀))
  have hδ_eq : θ_est pHat - θ₀ = M_clm U₀ + M_clm E := by
    have h := hfix pHat fun j ↦ (hcoord j).trans_le (min_le_left _ _)
    rw [show dpdScoreVec β (π (θ_est pHat)) (W (θ_est pHat)) pHat +
        (dpdInfoMatrix β (π θ₀) (W θ₀)).toEuclideanLin (θ_est pHat - θ₀) = U₀ + E by
      dsimp only [E]; abel] at h
    simpa only [map_add, M_clm, LinearMap.coe_toContinuousLinearMap'] using h
  have hU₀_le : ‖U₀‖ ≤ C₂ * ‖Δp‖ := by
    rw [show U₀ = A₀_clm Δp from dpdScoreVec_eq_toEuclideanLin_sub β (π θ₀) (W θ₀) pHat]
    exact (A₀_clm.le_opNorm Δp).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C₂]; linarith) (norm_nonneg _))
  have hCM : ‖M_clm‖ ≤ C_M := by dsimp [C_M]; linarith
  have hE1 := (hlin1 (θ_est pHat) (hθ_close.trans_le (min_le_left _ _))).2 pHat
  have hE2 := (hlin2 (θ_est pHat) (hθ_close.trans_le (min_le_right _ _))).2 pHat
  have hMU₀ := ((M_clm.le_opNorm U₀).trans (mul_le_mul_of_nonneg_right hCM (norm_nonneg _))).trans
    (mul_le_mul_of_nonneg_left hU₀_le hCM_pos.le)
  have hME1 : ‖M_clm E‖ ≤ (1 / 2) * (‖Δp‖ + ‖θ_est pHat - θ₀‖) :=
    ((M_clm.le_opNorm E).trans (mul_le_mul_of_nonneg_right hCM (norm_nonneg _))).trans <|
      (mul_le_mul_of_nonneg_left hE1 hCM_pos.le).trans_eq (by
        change C_M * ((1 / (2 * C_M)) * (‖Δp‖ + _)) = _
        field_simp [hCM_pos.ne'])
  have hrate : ‖θ_est pHat - θ₀‖ ≤ L_rate * ‖Δp‖ := by
    have hsum : ‖θ_est pHat - θ₀‖ ≤ C_M * (C₂ * ‖Δp‖) + (1 / 2) * (‖Δp‖ + ‖θ_est pHat - θ₀‖) := by
      calc ‖θ_est pHat - θ₀‖ = ‖M_clm U₀ + M_clm E‖ := congr_arg norm hδ_eq
        _ ≤ ‖M_clm U₀‖ + ‖M_clm E‖ := norm_add_le _ _
        _ ≤ C_M * (C₂ * ‖Δp‖) + (1 / 2) * (‖Δp‖ + ‖θ_est pHat - θ₀‖) := add_le_add hMU₀ hME1
    dsimp [L_rate]; linarith
  refine ⟨hrate, ?_⟩
  rw [show (θ_est pHat - θ₀) - M.toEuclideanLin U₀ = M_clm E by
    change (θ_est pHat - θ₀) - M_clm U₀ = M_clm E; rw [hδ_eq, add_sub_cancel_left]]
  have hcoef : 0 ≤ ε / (C_M * (1 + L_rate)) := div_nonneg hε.le (mul_pos hCM_pos h1L_pos).le
  exact ((M_clm.le_opNorm E).trans (mul_le_mul_of_nonneg_right hCM (norm_nonneg _))).trans <|
    (mul_le_mul_of_nonneg_left (hE2.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hrate) hcoef)) hCM_pos.le).trans_eq (by
        rw [show ‖Δp‖ + L_rate * ‖Δp‖ = (1 + L_rate) * ‖Δp‖ by ring]
        field_simp [hCM_pos.ne', h1L_pos.ne']; ring)

/-- **Deterministic first-order Bahadur expansion of the unconstrained MDPDE**: under
`IsRegularMultinomialModel Θ π W`, `θ₀ ∈ Θ`, and `0 ≤ β`, for every `ε > 0` there exist `L_rate`
and `δ > 0` such that `‖pHat - π θ₀‖₂ < δ` implies `‖θHat - θ₀‖ ≤ L_rate * ‖pHat - π θ₀‖₂`
and `‖(θHat - θ₀) - J_β(θ₀)⁻¹ U_β(θ₀; pHat)‖ ≤ ε * ‖pHat - π θ₀‖₂`. -/
theorem exists_norm_multinomialMDPDE_sub_linear_le
    {Θ : Set (EuclideanSpace ℝ I₀)} {π : EuclideanSpace ℝ I₀ → ι → ℝ}
    {W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ} {θ₀ : EuclideanSpace ℝ I₀} {β : ℝ}
    (hreg : IsRegularMultinomialModel Θ π W) (hθ₀ : θ₀ ∈ Θ) (hβ : 0 ≤ β)
    (θ_def : EuclideanSpace ℝ I₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L_rate : ℝ) (δ : ℝ), 0 < δ ∧ ∀ pHat : ι → ℝ,
      ‖WithLp.toLp 2 pHat - WithLp.toLp 2 (π θ₀)‖ < δ →
        ‖multinomialMDPDE Θ θ_def β π pHat - θ₀‖ ≤
          L_rate * ‖WithLp.toLp 2 pHat - WithLp.toLp 2 (π θ₀)‖ ∧
        ‖(multinomialMDPDE Θ θ_def β π pHat - θ₀) -
          (dpdInfoMatrix β (π θ₀) (W θ₀))⁻¹.toEuclideanLin
            (dpdScoreVec β (π θ₀) (W θ₀) pHat)‖ ≤
          ε * ‖WithLp.toLp 2 pHat - WithLp.toLp 2 (π θ₀)‖ := by
  let J₀ := dpdInfoMatrix β (π θ₀) (W θ₀)
  have hJ₀ : J₀.PosDef := hreg.posDef_dpdInfoMatrix β hθ₀
  obtain ⟨⟨δ_ex, hδ_ex_pos, hex⟩, htend⟩ :=
    exists_isMinOn_and_tendsto_multinomialMDPDE hreg hθ₀ hβ θ_def
  have huniv := univ_nonempty_of_isRegular hreg hθ₀
  let μ₀ : ℝ := Finset.univ.inf' huniv (π θ₀)
  have hμ₀_pos : 0 < μ₀ := (Finset.lt_inf'_iff huniv).mpr fun j _ ↦ hreg.pos hθ₀ j
  refine exists_norm_sub_linear_of_linearization_fixed_point hreg hθ₀ htend
    ⟨min (μ₀ / 2) δ_ex, lt_min (by positivity) hδ_ex_pos, fun pHat hp ↦ ?_⟩ hε
  have hp_pos (j : ι) : 0 ≤ pHat j := by
    linarith [(abs_lt.mp ((hp j).trans_le (min_le_left _ _))).1,
      Finset.inf'_le (π θ₀) (Finset.mem_univ j)]
  obtain ⟨hθ_in, hθ_min⟩ := isMinOn_multinomialMDPDE_of_exists θ_def
    (hex pHat fun j ↦ (hp j).trans_le (min_le_right _ _))
  rw [dpdScoreVec_eq_zero_of_isMinOn hreg hθ_in hβ hp_pos hθ_min, zero_add,
    Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    Matrix.nonsing_inv_mul J₀ (J₀.isUnit_iff_isUnit_det.mp hJ₀.isUnit),
    Matrix.toLpLin_one, LinearMap.id_apply]

/-- **Deterministic first-order Bahadur and KKT score expansion of the restricted MDPDE**: under
`IsRegularMultinomialModel Θ π W`, `θ₀ ∈ Θ`, `m ≠ 0`, `⟪m, θ₀⟫ - d = 0`, and `0 ≤ β`, for every
`ε > 0` there exist `L_rate` and `δ > 0` such that `‖pHat - π θ₀‖₂ < δ` implies
`‖θTilde - θ₀‖ ≤ L_rate * ‖pHat - π θ₀‖₂`,
`‖(θTilde - θ₀) - P_β(θ₀) U_β(θ₀; pHat)‖ ≤ ε * ‖pHat - π θ₀‖₂`, and
`‖U_β(θTilde; pHat) - ⟪Q_β(θ₀), U_β(θ₀; pHat)⟫ • m‖ ≤ ε * ‖pHat - π θ₀‖₂`. -/
theorem exists_norm_multinomialRestrictedMDPDE_sub_linear_le
    {Θ : Set (EuclideanSpace ℝ I₀)} {π : EuclideanSpace ℝ I₀ → ι → ℝ}
    {W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ} {θ₀ m : EuclideanSpace ℝ I₀} {d β : ℝ}
    (hreg : IsRegularMultinomialModel Θ π W) (hθ₀ : θ₀ ∈ Θ) (hm : m ≠ 0)
    (hnull : ⟪m, θ₀⟫ - d = 0) (hβ : 0 ≤ β) (θ_def : EuclideanSpace ℝ I₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L_rate : ℝ) (δ : ℝ), 0 < δ ∧ ∀ pHat : ι → ℝ,
      ‖WithLp.toLp 2 pHat - WithLp.toLp 2 (π θ₀)‖ < δ →
        ‖multinomialRestrictedMDPDE Θ θ_def β m d π pHat - θ₀‖ ≤
          L_rate * ‖WithLp.toLp 2 pHat - WithLp.toLp 2 (π θ₀)‖ ∧
        ‖(multinomialRestrictedMDPDE Θ θ_def β m d π pHat - θ₀) -
          (dpdConstraintP (dpdInfoMatrix β (π θ₀) (W θ₀)) m).toEuclideanLin
            (dpdScoreVec β (π θ₀) (W θ₀) pHat)‖ ≤
          ε * ‖WithLp.toLp 2 pHat - WithLp.toLp 2 (π θ₀)‖ ∧
        ‖dpdScoreVec β (π (multinomialRestrictedMDPDE Θ θ_def β m d π pHat))
          (W (multinomialRestrictedMDPDE Θ θ_def β m d π pHat)) pHat -
          ⟪dpdConstraintQ (dpdInfoMatrix β (π θ₀) (W θ₀)) m,
            dpdScoreVec β (π θ₀) (W θ₀) pHat⟫ • m‖ ≤
          ε * ‖WithLp.toLp 2 pHat - WithLp.toLp 2 (π θ₀)‖ := by
  let J₀ := dpdInfoMatrix β (π θ₀) (W θ₀); let Q₀ := dpdConstraintQ J₀ m
  have hJ₀ : J₀.PosDef := hreg.posDef_dpdInfoMatrix β hθ₀
  obtain ⟨⟨δ_ex, hδ_ex_pos, hex⟩, htend⟩ :=
    exists_isMinOn_and_tendsto_multinomialRestrictedMDPDE hreg hθ₀ hnull hβ θ_def
  have huniv := univ_nonempty_of_isRegular hreg hθ₀
  let μ₀ : ℝ := Finset.univ.inf' huniv (π θ₀)
  have hμ₀_pos : 0 < μ₀ := (Finset.lt_inf'_iff huniv).mpr fun j _ ↦ hreg.pos hθ₀ j
  let C_Q : ℝ := ‖Q₀‖ * ‖m‖ + 1
  have hCQ_pos : 0 < C_Q := by positivity
  let ε₁ := min ε (ε / (2 * C_Q))
  obtain ⟨L_rate, δ_p, hδ_p_pos, hp_est⟩ := exists_norm_sub_linear_of_linearization_fixed_point
    hreg hθ₀ htend (M := dpdConstraintP J₀ m)
    ⟨min (μ₀ / 2) δ_ex, lt_min (by positivity) hδ_ex_pos, fun pHat hp ↦ by
      have hp_pos (j : ι) : 0 ≤ pHat j := by
        linarith [(abs_lt.mp ((hp j).trans_le (min_le_left _ _))).1,
          Finset.inf'_le (π θ₀) (Finset.mem_univ j)]
      obtain ⟨hθ_in, hθ_min⟩ := isMinOn_multinomialRestrictedMDPDE_of_exists θ_def
        (hex pHat fun j ↦ (hp j).trans_le (min_le_right _ _))
      obtain ⟨⟨lam, hlam_eq, _⟩, _⟩ :=
        existsUnique_kkt_of_isMinOn_multinomialRestrictedSet hreg hθ_in hm hβ hp_pos hθ_min
      have horth : ⟪m, multinomialRestrictedMDPDE Θ θ_def β m d π pHat - θ₀⟫ = 0 := by
        rw [inner_sub_right]; linarith [(mem_multinomialRestrictedSet_iff.mp hθ_in).2]
      have hkkt : -J₀.toEuclideanLin (multinomialRestrictedMDPDE Θ θ_def β m d π pHat - θ₀) +
          lam • m = -(dpdScoreVec β (π (multinomialRestrictedMDPDE Θ θ_def β m d π pHat))
            (W (multinomialRestrictedMDPDE Θ θ_def β m d π pHat)) pHat +
            J₀.toEuclideanLin (multinomialRestrictedMDPDE Θ θ_def β m d π pHat - θ₀)) := by
        rw [show dpdScoreVec β (π (multinomialRestrictedMDPDE Θ θ_def β m d π pHat))
          (W (multinomialRestrictedMDPDE Θ θ_def β m d π pHat)) pHat = -(lam • m) from
          eq_neg_of_add_eq_zero_left hlam_eq]; abel
      exact (eq_dpdConstraintP_and_neg_inner_dpdConstraintQ_of_kkt hJ₀ hm hkkt horth).1⟩
    (lt_min hε (by positivity) : 0 < ε₁)
  obtain ⟨δ_lin, hδ_lin_pos, hlin⟩ := exists_norm_dpdScoreVec_linearization_le hreg hθ₀ β
    (by positivity : 0 < ε / (2 * C_Q * (1 + max L_rate 0)))
  obtain ⟨δ_cont, hδ_cont_pos, hδ_cont⟩ := Metric.tendsto_nhds_nhds.mp htend δ_lin hδ_lin_pos
  let δ := min (min (μ₀ / 2) δ_ex) (min δ_p δ_cont)
  refine ⟨L_rate, δ, lt_min (lt_min (by positivity) hδ_ex_pos) (lt_min hδ_p_pos hδ_cont_pos),
    fun pHat hpHat ↦ ?_⟩
  let Δp : EuclideanSpace ℝ ι := WithLp.toLp 2 pHat - WithLp.toLp 2 (π θ₀)
  have hcoord (j : ι) : |pHat j - π θ₀ j| < δ := by
    have hle : |pHat j - π θ₀ j| ≤ ‖Δp‖ := by
      simpa only [Δp, PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le Δp j
    exact hle.trans_lt hpHat
  have hp_pos (j : ι) : 0 ≤ pHat j := by
    linarith [(abs_lt.mp ((hcoord j).trans_le ((min_le_left _ _).trans (min_le_left _ _)))).1,
      Finset.inf'_le (π θ₀) (Finset.mem_univ j)]
  obtain ⟨hθ_in, hθ_min⟩ := isMinOn_multinomialRestrictedMDPDE_of_exists θ_def
    (hex pHat fun j ↦ (hcoord j).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨h1, h2⟩ := hp_est pHat (hpHat.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)), ?_⟩
  let θ₂ := multinomialRestrictedMDPDE Θ θ_def β m d π pHat
  obtain ⟨⟨lam, hlam_eq, _⟩, _⟩ :=
    existsUnique_kkt_of_isMinOn_multinomialRestrictedSet hreg hθ_in hm hβ hp_pos hθ_min
  have hθ₂_close : ‖θ₂ - θ₀‖ < δ_lin := by
    simpa only [dist_eq_norm] using hδ_cont ((dist_pi_lt_iff hδ_cont_pos).mpr fun j ↦ by
      simpa only [Real.dist_eq] using
        (hcoord j).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  let E := dpdScoreVec β (π θ₂) (W θ₂) pHat -
    (dpdScoreVec β (π θ₀) (W θ₀) pHat - J₀.toEuclideanLin (θ₂ - θ₀))
  have horth : ⟪m, θ₂ - θ₀⟫ = 0 := by
    rw [inner_sub_right]; linarith [(mem_multinomialRestrictedSet_iff.mp hθ_in).2]
  have hkkt : -J₀.toEuclideanLin (θ₂ - θ₀) + lam • m =
      -(dpdScoreVec β (π θ₀) (W θ₀) pHat + E) := by
    dsimp only [E]
    rw [show dpdScoreVec β (π θ₂) (W θ₂) pHat = -(lam • m) from eq_neg_of_add_eq_zero_left hlam_eq]
    abel
  have hlam_sol := (eq_dpdConstraintP_and_neg_inner_dpdConstraintQ_of_kkt hJ₀ hm hkkt horth).2
  have hsub_eq : dpdScoreVec β (π θ₂) (W θ₂) pHat -
      ⟪Q₀, dpdScoreVec β (π θ₀) (W θ₀) pHat⟫ • m = ⟪Q₀, E⟫ • m := by
    rw [show dpdScoreVec β (π θ₂) (W θ₂) pHat = (-lam) • m by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hlam_eq, hlam_sol, neg_neg, inner_add_right,
      add_smul, add_sub_cancel_left]
  rw [hsub_eq, norm_smul, Real.norm_eq_abs]
  have hE_le := (hlin θ₂ hθ₂_close).2 pHat
  have h1L : 0 < 1 + max L_rate 0 := by positivity
  calc |⟪Q₀, E⟫| * ‖m‖ ≤ (‖Q₀‖ * ‖m‖) * ‖E‖ :=
        (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm Q₀ E) (norm_nonneg m)).trans_eq
          (by ring)
    _ ≤ C_Q * ((ε / (2 * C_Q * (1 + max L_rate 0))) * (‖Δp‖ + max L_rate 0 * ‖Δp‖)) :=
        mul_le_mul (by dsimp [C_Q]; linarith) (hE_le.trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (norm_nonneg _)))) (by positivity))) (norm_nonneg _) hCQ_pos.le
    _ ≤ ε * ‖Δp‖ := by
        rw [show ‖Δp‖ + max L_rate 0 * ‖Δp‖ = (1 + max L_rate 0) * ‖Δp‖ by ring]
        have heq : C_Q * (ε / (2 * C_Q * (1 + max L_rate 0)) *
            ((1 + max L_rate 0) * ‖Δp‖)) = (ε / 2) * ‖Δp‖ := by
          field_simp [hCQ_pos.ne', h1L.ne']
        rw [heq]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

omit [DecidableEq ι] in
private lemma hasDerivAt_contamination_of_linear_approx
    {T : (ι → ℝ) → EuclideanSpace ℝ I₀} {π₀ Δ : ι → ℝ} {W₀ : Matrix ι I₀ ℝ}
    {θ₀ : EuclideanSpace ℝ I₀} {A : Matrix I₀ I₀ ℝ} {β : ℝ} (hT0 : T π₀ = θ₀)
    (hlin : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ pHat : ι → ℝ,
      ‖WithLp.toLp 2 pHat - WithLp.toLp 2 π₀‖ < δ →
        ‖(T pHat - θ₀) - A.toEuclideanLin (dpdScoreVec β π₀ W₀ pHat)‖ ≤
          η * ‖WithLp.toLp 2 pHat - WithLp.toLp 2 π₀‖) :
    HasDerivAt (fun ε : ℝ ↦ T (fun j ↦ (1 - ε) * π₀ j + ε * Δ j))
      (A.toEuclideanLin (dpdScoreVec β π₀ W₀ Δ)) 0 := by
  let g : ℝ → ι → ℝ := fun ε j ↦ (1 - ε) * π₀ j + ε * Δ j
  have hg0 : g 0 = π₀ := by ext j; simp [g]
  have hg_rw (ε : ℝ) : g ε = fun j ↦ π₀ j + ε * (Δ j - π₀ j) := by ext j; dsimp [g]; ring
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  let vΔ : EuclideanSpace ℝ ι := WithLp.toLp 2 Δ - WithLp.toLp 2 π₀
  let M : ℝ := ‖vΔ‖ + 1; have hM_pos : 0 < M := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := hlin (c / M) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hδ_pos hM_pos)] with ε hε
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
  have hnorm_g : ‖WithLp.toLp 2 (g ε) - WithLp.toLp 2 π₀‖ = |ε| * ‖vΔ‖ := by
    rw [show WithLp.toLp 2 (g ε) - WithLp.toLp 2 π₀ = ε • vΔ by ext j; simp [g, vΔ]; ring,
      norm_smul, Real.norm_eq_abs]
  have hbound := hδ (g ε) (by
    rw [hnorm_g]; exact ((mul_le_mul_of_nonneg_left (by dsimp [M]; linarith)
      (abs_nonneg ε)).trans_lt (mul_lt_mul_of_pos_right hε hM_pos)).trans_eq
      (div_mul_cancel₀ δ hM_pos.ne'))
  rw [hnorm_g, show A.toEuclideanLin (dpdScoreVec β π₀ W₀ (g ε)) =
    ε • A.toEuclideanLin (dpdScoreVec β π₀ W₀ Δ) by rw [hg_rw ε, ← smul_dpdScoreVec, map_smul]]
    at hbound
  rw [show T (g (0 + ε)) - T (g 0) - ε • A.toEuclideanLin (dpdScoreVec β π₀ W₀ Δ) =
    (T (g ε) - θ₀) - ε • A.toEuclideanLin (dpdScoreVec β π₀ W₀ Δ) by rw [zero_add, hg0, hT0],
    Real.norm_eq_abs]
  exact hbound.trans (by
    calc (c / M) * (|ε| * ‖vΔ‖) ≤ (c / M) * (|ε| * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by dsimp [M]; linarith)
            (abs_nonneg ε)) (by positivity)
      _ = c * |ε| := by field_simp [hM_pos.ne'])

/-- **Exact population Gâteaux influence function of the unconstrained MDPDE**. -/
theorem hasDerivAt_multinomialMDPDE_contamination
    {Θ : Set (EuclideanSpace ℝ I₀)} {π : EuclideanSpace ℝ I₀ → ι → ℝ}
    {W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ} {θ₀ : EuclideanSpace ℝ I₀} {β : ℝ}
    (hreg : IsRegularMultinomialModel Θ π W) (hθ₀ : θ₀ ∈ Θ) (hβ : 0 ≤ β)
    (θ_def : EuclideanSpace ℝ I₀) (Δ : ι → ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦ multinomialMDPDE Θ θ_def β π (fun j ↦ (1 - ε) * π θ₀ j + ε * Δ j))
      (dpdUnconstrainedIF β (π θ₀) (W θ₀) Δ) 0 := by
  rw [dpdUnconstrainedIF_def]
  exact hasDerivAt_contamination_of_linear_approx (multinomialMDPDE_self hreg hθ₀ hβ θ_def)
    fun η hη ↦ by
      obtain ⟨_, δ, hδ_pos, hδ⟩ :=
        exists_norm_multinomialMDPDE_sub_linear_le hreg hθ₀ hβ θ_def hη
      exact ⟨δ, hδ_pos, fun pHat hp ↦ (hδ pHat hp).2⟩

/-- **Exact population Gâteaux influence function of the linearly restricted MDPDE**
(Ghosh, 2015). -/
theorem hasDerivAt_multinomialRestrictedMDPDE_contamination
    {Θ : Set (EuclideanSpace ℝ I₀)} {π : EuclideanSpace ℝ I₀ → ι → ℝ}
    {W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ} {θ₀ m : EuclideanSpace ℝ I₀} {d β : ℝ}
    (hreg : IsRegularMultinomialModel Θ π W) (hθ₀ : θ₀ ∈ Θ) (hm : m ≠ 0)
    (hnull : ⟪m, θ₀⟫ - d = 0) (hβ : 0 ≤ β) (θ_def : EuclideanSpace ℝ I₀) (Δ : ι → ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦
        multinomialRestrictedMDPDE Θ θ_def β m d π (fun j ↦ (1 - ε) * π θ₀ j + ε * Δ j))
      (dpdRestrictedIF β (π θ₀) (W θ₀) m Δ) 0 := by
  rw [dpdRestrictedIF_def]
  exact hasDerivAt_contamination_of_linear_approx
    (multinomialRestrictedMDPDE_self hreg hθ₀ hnull hβ θ_def) fun η hη ↦ by
      obtain ⟨_, δ, hδ_pos, hδ⟩ :=
        exists_norm_multinomialRestrictedMDPDE_sub_linear_le hreg hθ₀ hm hnull hβ θ_def hη
      exact ⟨δ, hδ_pos, fun pHat hp ↦ (hδ pHat hp).2.1⟩

end InfluenceFunctions

end PaperLib.ProbabilityTheory
