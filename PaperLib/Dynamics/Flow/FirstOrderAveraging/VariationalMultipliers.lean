module

public import PaperLib.Dynamics.Flow.FirstOrderAveraging.PeriodicAveraging
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Analysis.ODE.DysonSeries

import PaperLib.Analysis.Matrix.Perturbation
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Variational Monodromy Asymptotics and Characteristic Multipliers

Variational generator, fundamental operator, monodromy asymptotics, characteristic multiplier
expansions, and Jordan-block sharpness for `x'(t) = ε • G t (x t) + ε ^ 2 • R t (x t) ε`.

## Main declarations

- `PaperLib.Dynamics.averagedVariationalGenerator`, `PaperLib.Dynamics.averagedVariationalOp`,
  `PaperLib.Dynamics.averagedMonodromyOp`,
  `PaperLib.Dynamics.averagedVariationalGeneratorMatrix`,
  `PaperLib.Dynamics.averagedVariationalMatrix`, `PaperLib.Dynamics.averagedMonodromyMatrix`,
  `PaperLib.Dynamics.IsCharacteristicMultiplier`: variational generator, fundamental
  operator/matrix, monodromy operator/matrix, and complex characteristic multipliers.
- `PaperLib.Dynamics.exists_norm_averagedMonodromyOp_sub_exp_le_sq`,
  `PaperLib.Dynamics.exists_norm_averagedMonodromyMatrix_sub_exp_le_sq`,
  `PaperLib.Dynamics.exists_abs_averagedMonodromyMatrix_sub_exp_le_sq`,
  `PaperLib.Dynamics.exists_periodic_orbit_with_averagedMonodromy_asymptotics`: `O(ε²)` averaged
  monodromy asymptotic expansions.
- `PaperLib.Dynamics.rescaledMonodromyMatrix`,
  `PaperLib.Dynamics.exists_det_one_sub_ne_zero_of_det_ne_zero`,
  `PaperLib.Dynamics.exists_isCharacteristicMultiplier_simple_root`,
  `PaperLib.Dynamics.exists_norm_sub_exp_le_of_diagonalizable`: rescaled spectral correspondence,
  unconditional absence of unit multipliers for `J.det ≠ 0`, and `O(ε²)` characteristic multiplier
  expansions for simple eigenvalues and diagonalizable averaged Jacobians.
- `PaperLib.Dynamics.jordanSharpnessBaseMatrix`,
  `PaperLib.Dynamics.jordanSharpnessPerturbMatrix`, `PaperLib.Dynamics.jordanSharpnessField`,
  `PaperLib.Dynamics.jordanSharpnessRemainder`,
  `PaperLib.Dynamics.averagedMonodromyMatrix_jordanSharpness_eq_exp`,
  `PaperLib.Dynamics.isCharacteristicMultiplier_jordanSharpness_iff`,
  `PaperLib.Dynamics.abs_exp_jordanSharpness_sub_exp_bounds`,
  `PaperLib.Dynamics.not_isBigO_sq_jordanSharpness`: `2 × 2` Jordan-block witness exhibiting
  `Θ(ε^(3/2))` multiplier splitting.
-/

public section

open Filter Function MeasureTheory Metric Polynomial Set Topology
open scoped ContDiff Interval Nat NNReal

namespace PaperLib.Dynamics

/-! ## Section 1: Variational Generator, Fundamental Operator, and Matrix Monodromy -/

section VariationalDefinitions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma fderiv_slice_G_eq {Ω : Set E} (hΩ : IsOpen Ω) {G : ℝ → E → E}
    (hG : ContDiffOn ℝ 1 (fun p : ℝ × E ↦ G p.1 p.2) (univ ×ˢ Ω)) {t : ℝ} {y : E} (hy : y ∈ Ω) :
    fderiv ℝ (G t) y =
      fderiv ℝ (fun p : ℝ × E ↦ G p.1 p.2) (t, y) ∘L ContinuousLinearMap.inr ℝ ℝ E :=
  (((hG.differentiableOn one_ne_zero).differentiableAt
    ((isOpen_univ.prod hΩ).mem_nhds ⟨mem_univ _, hy⟩)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y)).fderiv

private lemma fderiv_slice_R_eq {ε₀ : ℝ} {Ω : Set E} (hΩ : IsOpen Ω) {R : ℝ → E → ℝ → E}
    (hR : ContDiffOn ℝ 1 (fun p : ℝ × E × ℝ ↦ R p.1 p.2.1 p.2.2)
      ((univ : Set ℝ) ×ˢ Ω ×ˢ Ioo (-ε₀) ε₀))
    {t ε : ℝ} {y : E} (hy : y ∈ Ω) (hε : ε ∈ Ioo (-ε₀) ε₀) :
    fderiv ℝ (fun z ↦ R t z ε) y = fderiv ℝ (fun p : ℝ × E × ℝ ↦ R p.1 p.2.1 p.2.2) (t, y, ε) ∘L
      (ContinuousLinearMap.inr ℝ ℝ (E × ℝ) ∘L ContinuousLinearMap.inl ℝ E ℝ) := by
  have hdiff : DifferentiableAt ℝ (fun p : ℝ × E × ℝ ↦ R p.1 p.2.1 p.2.2) (t, y, ε) :=
    (hR.differentiableOn one_ne_zero).differentiableAt
      ((isOpen_univ.prod (hΩ.prod isOpen_Ioo)).mem_nhds ⟨mem_univ _, hy, hε⟩)
  exact (hdiff.hasFDerivAt.comp y ((hasFDerivAt_prodMk_right (𝕜 := ℝ) t (y, ε)).comp y
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) y ε))).fderiv

private lemma continuous_fderiv_slice_G {Ω : Set E} (hΩ : IsOpen Ω) {G : ℝ → E → E}
    (hG : ContDiffOn ℝ 1 (fun p : ℝ × E ↦ G p.1 p.2) (univ ×ˢ Ω))
    {γ : ℝ → E} (hγ : Continuous γ) (hγ_mem : ∀ t, γ t ∈ Ω) :
    Continuous fun t ↦ fderiv ℝ (G t) (γ t) :=
  (((hG.continuousOn_fderiv_of_isOpen (isOpen_univ.prod hΩ) le_rfl).comp_continuous
    (continuous_id.prodMk hγ) fun t ↦ ⟨mem_univ _, hγ_mem t⟩).clm_comp continuous_const).congr
    fun t ↦ (fderiv_slice_G_eq hΩ hG (hγ_mem t)).symm

private lemma continuous_fderiv_slice_R {ε₀ : ℝ} {Ω : Set E} (hΩ : IsOpen Ω) {R : ℝ → E → ℝ → E}
    (hR : ContDiffOn ℝ 1 (fun p : ℝ × E × ℝ ↦ R p.1 p.2.1 p.2.2)
      ((univ : Set ℝ) ×ˢ Ω ×ˢ Ioo (-ε₀) ε₀))
    {γ : ℝ → E} (hγ : Continuous γ) (hγ_mem : ∀ t, γ t ∈ Ω) {ε : ℝ} (hε : ε ∈ Ioo (-ε₀) ε₀) :
    Continuous fun t ↦ fderiv ℝ (fun z ↦ R t z ε) (γ t) :=
  (((hR.continuousOn_fderiv_of_isOpen (isOpen_univ.prod (hΩ.prod isOpen_Ioo))
    le_rfl).comp_continuous (continuous_id.prodMk (hγ.prodMk continuous_const)) fun t ↦
      ⟨mem_univ _, hγ_mem t, hε⟩).clm_comp continuous_const).congr
    fun t ↦ (fderiv_slice_R_eq hΩ hR (hγ_mem t) hε).symm

section ExplicitArgs
variable (G : ℝ → E → E) (R : ℝ → E → ℝ → E) (x : ℝ → ℝ → E)
/-- The **variational generator** `ε • D_x G(t, x(t, ε)) + ε ^ 2 • D_x R(t, x(t, ε), ε)`. -/
noncomputable def averagedVariationalGenerator (ε t : ℝ) : E →L[ℝ] E :=
  ε • fderiv ℝ (G t) (x t ε) + ε ^ 2 • fderiv ℝ (fun y ↦ R t y ε) (x t ε)

/-- Defining equality for `PaperLib.Dynamics.averagedVariationalGenerator`. -/
theorem averagedVariationalGenerator_def (ε t : ℝ) : averagedVariationalGenerator G R x ε t =
    ε • fderiv ℝ (G t) (x t ε) + ε ^ 2 • fderiv ℝ (fun y ↦ R t y ε) (x t ε) := by
  rw [averagedVariationalGenerator]

/-- Pointwise evaluation of `PaperLib.Dynamics.averagedVariationalGenerator`. -/
theorem averagedVariationalGenerator_apply (ε t : ℝ) (v : E) :
    averagedVariationalGenerator G R x ε t v =
      ε • fderiv ℝ (G t) (x t ε) v + ε ^ 2 • fderiv ℝ (fun y ↦ R t y ε) (x t ε) v := by
  rw [averagedVariationalGenerator]; rfl

/-- At `ε = 0`, `PaperLib.Dynamics.averagedVariationalGenerator` vanishes identically. -/
@[simp, grind =] theorem averagedVariationalGenerator_zero_eps (t : ℝ) :
    averagedVariationalGenerator G R x 0 t = 0 := by simp [averagedVariationalGenerator]

/-- The **fundamental variational operator** `Φ(t, ε)` via `TauCeti.dysonSeriesLeft`. -/
noncomputable def averagedVariationalOp (ε t : ℝ) : E →L[ℝ] E :=
  TauCeti.dysonSeriesLeft (averagedVariationalGenerator G R x ε) t

/-- Defining equality for `PaperLib.Dynamics.averagedVariationalOp`. -/
theorem averagedVariationalOp_def (ε t : ℝ) : averagedVariationalOp G R x ε t =
    TauCeti.dysonSeriesLeft (averagedVariationalGenerator G R x ε) t := by
  rw [averagedVariationalOp]

/-- At `t = 0`, `PaperLib.Dynamics.averagedVariationalOp` equals the identity. -/
@[simp, grind =] theorem averagedVariationalOp_zero_time (ε : ℝ) :
    averagedVariationalOp G R x ε 0 = ContinuousLinearMap.id ℝ E := TauCeti.dysonSeriesLeft_zero _

/-- At `ε = 0`, `PaperLib.Dynamics.averagedVariationalOp` equals the identity on a Banach space. -/
@[simp, grind =] theorem averagedVariationalOp_zero_eps [CompleteSpace E] (t : ℝ) :
    averagedVariationalOp G R x 0 t = ContinuousLinearMap.id ℝ E := by
  rw [averagedVariationalOp_def, show averagedVariationalGenerator G R x 0 = fun _ ↦ 0 from
    funext (averagedVariationalGenerator_zero_eps G R x), TauCeti.dysonSeriesLeft_const,
    smul_zero, NormedSpace.exp_zero]; rfl

/-- The **variational monodromy operator** `Φ(T, ε)` over period `T`. -/
noncomputable def averagedMonodromyOp (T ε : ℝ) : E →L[ℝ] E := averagedVariationalOp G R x ε T

/-- Defining equality for `PaperLib.Dynamics.averagedMonodromyOp`. -/
theorem averagedMonodromyOp_def (T ε : ℝ) :
    averagedMonodromyOp G R x T ε = averagedVariationalOp G R x ε T := by
  rw [averagedMonodromyOp]

/-- Over `T = 0`, `PaperLib.Dynamics.averagedMonodromyOp` equals the identity. -/
@[simp, grind =] theorem averagedMonodromyOp_zero_period (ε : ℝ) :
    averagedMonodromyOp G R x 0 ε = ContinuousLinearMap.id ℝ E :=
  averagedVariationalOp_zero_time G R x ε

/-- At `ε = 0`, `PaperLib.Dynamics.averagedMonodromyOp` equals the identity on a Banach space. -/
@[simp, grind =] theorem averagedMonodromyOp_zero_eps [CompleteSpace E] (T : ℝ) :
    averagedMonodromyOp G R x T 0 = ContinuousLinearMap.id ℝ E :=
  averagedVariationalOp_zero_eps G R x T
end ExplicitArgs

/-- Continuity in time `t` of `PaperLib.Dynamics.averagedVariationalGenerator`. -/
theorem continuous_averagedVariationalGenerator {ε₀ : ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    {G : ℝ → E → E} (hG : ContDiffOn ℝ 1 (fun p : ℝ × E ↦ G p.1 p.2) (univ ×ˢ Ω))
    {R : ℝ → E → ℝ → E} (hR : ContDiffOn ℝ 1 (fun p : ℝ × E × ℝ ↦ R p.1 p.2.1 p.2.2)
      ((univ : Set ℝ) ×ˢ Ω ×ˢ Ioo (-ε₀) ε₀)) {x : ℝ → ℝ → E} {ε : ℝ} (hε : ε ∈ Ioo (-ε₀) ε₀)
    (hx_cont : Continuous fun t ↦ x t ε) (hx_mem : ∀ t, x t ε ∈ Ω) :
    Continuous (averagedVariationalGenerator G R x ε) :=
  ((continuous_fderiv_slice_G hΩ hG hx_cont hx_mem).const_smul ε).add
    ((continuous_fderiv_slice_R hΩ hR hx_cont hx_mem hε).const_smul (ε ^ 2))

/-- The fundamental variational operator solves `d/dt Φ(t, ε) = A(t, ε) ∘ Φ(t, ε)`. -/
theorem hasDerivAt_averagedVariationalOp [CompleteSpace E] {G : ℝ → E → E}
    {R : ℝ → E → ℝ → E} {x : ℝ → ℝ → E} {ε : ℝ}
    (hcont : Continuous (averagedVariationalGenerator G R x ε)) (t : ℝ) :
    HasDerivAt (averagedVariationalOp G R x ε)
      (averagedVariationalGenerator G R x ε t ∘L averagedVariationalOp G R x ε t) t :=
  TauCeti.hasDerivAt_dysonSeriesLeft hcont t

/-- Uniqueness for `w'(t) = averagedVariationalGenerator G R x ε t (w t)` on a Banach space. -/
theorem eq_averagedVariationalOp_apply [CompleteSpace E] {G : ℝ → E → E}
    {R : ℝ → E → ℝ → E} {x : ℝ → ℝ → E} {ε : ℝ}
    (hcont : Continuous (averagedVariationalGenerator G R x ε)) {w : ℝ → E}
    (hw : ∀ t, HasDerivAt w (averagedVariationalGenerator G R x ε t (w t)) t) (t : ℝ) :
    w t = averagedVariationalOp G R x ε t (w 0) := TauCeti.eq_dysonSeriesLeft_apply hcont hw t
end VariationalDefinitions

section MatrixVariationalDefinitions
open scoped Matrix.Norms.Operator
private lemma toEuclideanCLM_toMatrix_basisFun {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L.toLinearMap) = L :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).apply_symm_apply L

private lemma continuous_toMatrix_basisFun_clm {n : ℕ} :
    Continuous (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L.toLinearMap) :=
  LinearMap.continuous_of_finiteDimensional
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm.toAlgEquiv.toLinearEquiv.toLinearMap

section ExplicitMatrixArgs
variable {n : ℕ} (G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  (R : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
  (x : ℝ → ℝ → EuclideanSpace ℝ (Fin n))
/-- Matrix of `PaperLib.Dynamics.averagedVariationalGenerator` in
`EuclideanSpace.basisFun (Fin n) ℝ`. -/
noncomputable def averagedVariationalGeneratorMatrix (ε t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (averagedVariationalGenerator G R x ε t).toLinearMap

/-- Defining equality for `PaperLib.Dynamics.averagedVariationalGeneratorMatrix`. -/
theorem averagedVariationalGeneratorMatrix_def (ε t : ℝ) :
    averagedVariationalGeneratorMatrix G R x ε t = LinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (averagedVariationalGenerator G R x ε t).toLinearMap := by
  rw [averagedVariationalGeneratorMatrix]

/-- At `ε = 0`, `PaperLib.Dynamics.averagedVariationalGeneratorMatrix` vanishes identically. -/
@[simp, grind =] theorem averagedVariationalGeneratorMatrix_zero_eps (t : ℝ) :
    averagedVariationalGeneratorMatrix G R x 0 t = 0 := by simp [averagedVariationalGeneratorMatrix]

/-- `Matrix.toEuclideanCLM` recovers `averagedVariationalGenerator` from its matrix. -/
@[simp] theorem toEuclideanCLM_averagedVariationalGeneratorMatrix (ε t : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (averagedVariationalGeneratorMatrix G R x ε t) =
      averagedVariationalGenerator G R x ε t := toEuclideanCLM_toMatrix_basisFun _

/-- The **fundamental variational matrix** via `TauCeti.dysonSeriesLeft`. -/
noncomputable def averagedVariationalMatrix (ε t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  TauCeti.dysonSeriesLeft (averagedVariationalGeneratorMatrix G R x ε) t

/-- Defining equality for `PaperLib.Dynamics.averagedVariationalMatrix`. -/
theorem averagedVariationalMatrix_def (ε t : ℝ) : averagedVariationalMatrix G R x ε t =
    TauCeti.dysonSeriesLeft (averagedVariationalGeneratorMatrix G R x ε) t := by
  rw [averagedVariationalMatrix]

/-- At `t = 0`, `PaperLib.Dynamics.averagedVariationalMatrix` equals `1`. -/
@[simp, grind =] theorem averagedVariationalMatrix_zero_time (ε : ℝ) :
    averagedVariationalMatrix G R x ε 0 = 1 := TauCeti.dysonSeriesLeft_zero _

/-- At `ε = 0`, `PaperLib.Dynamics.averagedVariationalMatrix` equals `1`. -/
@[simp, grind =] theorem averagedVariationalMatrix_zero_eps (t : ℝ) :
    averagedVariationalMatrix G R x 0 t = 1 := by
  rw [averagedVariationalMatrix_def, show averagedVariationalGeneratorMatrix G R x 0 = fun _ ↦ 0
    from funext (averagedVariationalGeneratorMatrix_zero_eps G R x),
    TauCeti.dysonSeriesLeft_const, smul_zero, NormedSpace.exp_zero]

/-- The **variational monodromy matrix** on `EuclideanSpace ℝ (Fin n)` over period `T`. -/
noncomputable def averagedMonodromyMatrix (T ε : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  averagedVariationalMatrix G R x ε T

/-- Defining equality for `PaperLib.Dynamics.averagedMonodromyMatrix`. -/
theorem averagedMonodromyMatrix_def (T ε : ℝ) :
    averagedMonodromyMatrix G R x T ε = averagedVariationalMatrix G R x ε T := by
  rw [averagedMonodromyMatrix]

/-- Over `T = 0`, `PaperLib.Dynamics.averagedMonodromyMatrix` equals `1`. -/
@[simp, grind =] theorem averagedMonodromyMatrix_zero_period (ε : ℝ) :
    averagedMonodromyMatrix G R x 0 ε = 1 := averagedVariationalMatrix_zero_time G R x ε

/-- At `ε = 0`, `PaperLib.Dynamics.averagedMonodromyMatrix` equals `1`. -/
@[simp, grind =] theorem averagedMonodromyMatrix_zero_eps (T : ℝ) :
    averagedMonodromyMatrix G R x T 0 = 1 := averagedVariationalMatrix_zero_eps G R x T
end ExplicitMatrixArgs

section MatrixProps
variable {n : ℕ} {G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {R : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
  {x : ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {ε : ℝ}
/-- The fundamental variational matrix solves `Φ'(t) = A(t, ε) * Φ(t)`. -/
theorem hasDerivAt_averagedVariationalMatrix
    (hcont : Continuous (averagedVariationalGenerator G R x ε)) (t : ℝ) :
    HasDerivAt (averagedVariationalMatrix G R x ε)
      (averagedVariationalGeneratorMatrix G R x ε t * averagedVariationalMatrix G R x ε t) t :=
  TauCeti.hasDerivAt_dysonSeriesLeft (continuous_toMatrix_basisFun_clm.comp hcont) t

/-- Matrix representation of `averagedVariationalOp` equals `averagedVariationalMatrix`. -/
theorem toMatrix_averagedVariationalOp_eq_averagedVariationalMatrix
    (hcont : Continuous (averagedVariationalGenerator G R x ε)) (t : ℝ) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (averagedVariationalOp G R x ε t).toLinearMap =
      averagedVariationalMatrix G R x ε t := by
  let toM : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      Matrix (Fin n) (Fin n) ℝ :=
    { toLinearMap := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm.toAlgEquiv.toLinearMap
      cont := continuous_toMatrix_basisFun_clm }
  have hf : ∀ s, HasDerivAt (fun r ↦ toM (averagedVariationalOp G R x ε r))
      (averagedVariationalGeneratorMatrix G R x ε s * toM (averagedVariationalOp G R x ε s)) s :=
    fun s ↦ (toM.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_averagedVariationalOp hcont s)).congr_deriv (by
        change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm
          (averagedVariationalGenerator G R x ε s * averagedVariationalOp G R x ε s) = _
        rw [map_mul]; rfl)
  have h0 : toM (averagedVariationalOp G R x ε 0) = 1 := by
    rw [averagedVariationalOp_zero_time]
    exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm.map_one
  have huniq := TauCeti.eq_dysonSeriesLeft_mul (continuous_toMatrix_basisFun_clm.comp hcont) hf t
  rw [h0, mul_one] at huniq; exact huniq

/-- `Matrix.toEuclideanCLM` sends `averagedVariationalMatrix` to `averagedVariationalOp`. -/
theorem toEuclideanCLM_averagedVariationalMatrix
    (hcont : Continuous (averagedVariationalGenerator G R x ε)) (t : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (averagedVariationalMatrix G R x ε t) =
      averagedVariationalOp G R x ε t := by
  rw [← toMatrix_averagedVariationalOp_eq_averagedVariationalMatrix hcont t]
  exact toEuclideanCLM_toMatrix_basisFun _

/-- Matrix representation of `averagedMonodromyOp` coincides with `averagedMonodromyMatrix`. -/
theorem toMatrix_averagedMonodromyOp_eq_averagedMonodromyMatrix
    (hcont : Continuous (averagedVariationalGenerator G R x ε)) (T : ℝ) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (averagedMonodromyOp G R x T ε).toLinearMap =
      averagedMonodromyMatrix G R x T ε :=
  toMatrix_averagedVariationalOp_eq_averagedVariationalMatrix hcont T

/-- `Matrix.toEuclideanCLM` sends `averagedMonodromyMatrix` to `averagedMonodromyOp`. -/
theorem toEuclideanCLM_averagedMonodromyMatrix
    (hcont : Continuous (averagedVariationalGenerator G R x ε)) (T : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (averagedMonodromyMatrix G R x T ε) =
      averagedMonodromyOp G R x T ε :=
  toEuclideanCLM_averagedVariationalMatrix hcont T
end MatrixProps
end MatrixVariationalDefinitions

section CharacteristicMultipliers
/-- `μ : ℂ` is a **characteristic multiplier** of `M` when it is a root of
`(M.map (algebraMap ℝ ℂ)).charpoly`. -/
def IsCharacteristicMultiplier {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) : Prop :=
  (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ

/-- Defining equality for `PaperLib.Dynamics.IsCharacteristicMultiplier`. -/
theorem isCharacteristicMultiplier_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) :
    IsCharacteristicMultiplier M μ = (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ := by
  rw [IsCharacteristicMultiplier]

/-- Characterization of `PaperLib.Dynamics.IsCharacteristicMultiplier` as a root of `charpoly`. -/
@[simp, grind =] theorem isCharacteristicMultiplier_iff {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) :
    IsCharacteristicMultiplier M μ ↔ (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ := Iff.rfl

/-- `IsCharacteristicMultiplier M μ` iff `det (μ • 1 - M_ℂ) = 0`. -/
theorem isCharacteristicMultiplier_iff_det_smul_one_sub_eq_zero {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) :
    IsCharacteristicMultiplier M μ ↔
      (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M.map (algebraMap ℝ ℂ)).det = 0 := by
  rw [isCharacteristicMultiplier_iff, Polynomial.IsRoot.def, Matrix.eval_charpoly]
  have hsc : Matrix.scalar (Fin n) μ = μ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j; by_cases h : i = j <;> simp [Matrix.scalar_apply, h]
  rw [hsc]

/-- `IsCharacteristicMultiplier M μ` iff `μ` is an eigenvalue of `Matrix.toLin' M_ℂ`. -/
theorem isCharacteristicMultiplier_iff_hasEigenvalue_toLin' {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) : IsCharacteristicMultiplier M μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' (M.map (algebraMap ℝ ℂ))) μ := by
  rw [isCharacteristicMultiplier_iff, ← Matrix.charpoly_toLin' (M.map (algebraMap ℝ ℂ)),
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly]

/-- `IsCharacteristicMultiplier M μ` iff `μ` is an eigenvalue of `Matrix.toEuclideanLin M_ℂ`. -/
theorem isCharacteristicMultiplier_iff_hasEigenvalue_toEuclideanLin {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) : IsCharacteristicMultiplier M μ ↔
      Module.End.HasEigenvalue (Matrix.toEuclideanLin (M.map (algebraMap ℝ ℂ))) μ := by
  rw [isCharacteristicMultiplier_iff,
    ← Matrix.charpoly_toLin (M.map (algebraMap ℝ ℂ)) (EuclideanSpace.basisFun (Fin n) ℂ).toBasis,
    ← Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]

/-- `IsCharacteristicMultiplier M μ` iff `M_ℂ` has a nonzero eigenvector for `μ`. -/
theorem isCharacteristicMultiplier_iff_exists_mulVec_eq_smul {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) : IsCharacteristicMultiplier M μ ↔
      ∃ v : Fin n → ℂ, v ≠ 0 ∧ Matrix.mulVec (M.map (algebraMap ℝ ℂ)) v = μ • v := by
  rw [isCharacteristicMultiplier_iff, ← Matrix.mem_spectrum_iff_isRoot_charpoly,
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
end CharacteristicMultipliers

/-! ## Section 2: Averaged Monodromy Asymptotic Expansion -/

section MonodromyAsymptotics

private lemma norm_dysonTerm_le_of_nonneg {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {p : ℝ → B} {R C : ℝ} (hR : 0 ≤ R) (hC : ∀ s ∈ Icc 0 R, ‖p s‖ ≤ C)
    (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (htR : t ≤ R) :
    ‖TauCeti.dysonTerm p n t‖ ≤ ‖(1 : B)‖ * (C * t) ^ n / n ! := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hR⟩)
    set K := ‖(1 : B)‖ * C ^ (n + 1) / (n ! : ℝ)
    have hbd : ∀ s ∈ Ι (0 : ℝ) t, ‖TauCeti.dysonTerm p n s * p s‖ ≤ K * s ^ n := fun s hs ↦ by
      rw [uIoc_of_le ht0] at hs
      exact ((norm_mul_le _ _).trans (mul_le_mul (ih hs.1.le (hs.2.trans htR))
        (hC s ⟨hs.1.le, hs.2.trans htR⟩) (norm_nonneg _)
        (by positivity [hs.1.le]))).trans_eq (by simp only [K]; ring)
    rw [TauCeti.dysonTerm_succ]
    refine (intervalIntegral.norm_integral_le_of_norm_le ht0
      (ae_of_all volume fun s hs ↦ hbd s (by rwa [uIoc_of_le ht0]))
      ((by fun_prop : Continuous fun s : ℝ ↦ K * s ^ n).intervalIntegrable 0 t)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
      sub_zero, Nat.factorial_succ, mul_pow]; simp only [K]; push_cast; field_simp

private lemma norm_exp_sub_one_sub_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {z : 𝔸} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖NormedSpace.exp z - 1 - z‖ ≤ ‖z‖ ^ 2 * Real.exp R := by
  have hsum : HasSum (fun n : ℕ ↦ (n !⁻¹ : ℝ) • z ^ n) (NormedSpace.exp z) := by
    simpa [NormedSpace.exp_eq_tsum (𝕂 := ℝ)] using NormedSpace.expSeries_hasSum_exp_of_mem_ball'
      (𝕂 := ℝ) z (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
  have htail : HasSum (fun k : ℕ ↦ (((k + 2)! : ℝ)⁻¹) • z ^ (k + 2))
      (NormedSpace.exp z - 1 - z) := by
    simpa [Finset.sum_range_succ, Nat.factorial, sub_sub] using (hasSum_nat_add_iff' 2).mpr hsum
  have hmaj : Summable fun k : ℕ ↦ ‖z‖ ^ 2 * (R ^ k / k !) :=
    (Real.summable_pow_div_factorial R).mul_left (‖z‖ ^ 2)
  have hle (k : ℕ) : ‖(((k + 2)! : ℝ)⁻¹) • z ^ (k + 2)‖ ≤ ‖z‖ ^ 2 * (R ^ k / k !) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hzpow : ‖z‖ ^ (k + 2) ≤ ‖z‖ ^ 2 * R ^ k := by
      rw [pow_add, mul_comm (‖z‖ ^ k)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz k) (sq_nonneg _)
    have hinv : ((k + 2)! : ℝ)⁻¹ ≤ (k ! : ℝ)⁻¹ := inv_anti₀ (Nat.cast_pos.mpr
      (Nat.factorial_pos k)) (by exact_mod_cast Nat.factorial_le (Nat.le_add_right k 2))
    exact (mul_le_mul hinv ((norm_pow_le' z (Nat.succ_pos (k + 1))).trans hzpow) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hbd := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hmaj
  refine ((norm_tsum_le_tsum_norm hbd).trans' (by rw [htail.tsum_eq])).trans
    ((hbd.tsum_le_tsum hle hmaj).trans_eq ?_)
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma exists_local_fderiv_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T ε₀ ε₁ : ℝ} (hT : 0 < T) (hε₁ : 0 < ε₁) (hε₁₀ : ε₁ ≤ ε₀)
    {Ω : Set E} (hΩ : IsOpen Ω) {a : E} (ha : a ∈ Ω)
    {G : ℝ → E → E} (hG : ContDiffOn ℝ 2 (fun p : ℝ × E ↦ G p.1 p.2) (univ ×ˢ Ω))
    {R : ℝ → E → ℝ → E} (hR : ContDiffOn ℝ 1 (fun p : ℝ × E × ℝ ↦ R p.1 p.2.1 p.2.2)
      ((univ : Set ℝ) ×ˢ Ω ×ˢ Ioo (-ε₀) ε₀)) :
    ∃ ρ > 0, ∃ δ₀ ∈ Ioo 0 ε₁, ∃ K_G ≥ 0, ∃ L_G ≥ 0, ∃ K_R ≥ 0, ball a ρ ⊆ Ω ∧
      ∀ t ∈ Icc 0 T, ∀ y ∈ ball a ρ, ∀ ε ∈ Ioo (-δ₀) δ₀, ‖fderiv ℝ (G t) y‖ ≤ K_G ∧
        ‖fderiv ℝ (G t) y - fderiv ℝ (G t) a‖ ≤ L_G * ‖y - a‖ ∧
        ‖fderiv ℝ (fun z ↦ R t z ε) y‖ ≤ K_R := by
  let S_G : Set (ℝ × E) := univ ×ˢ Ω; have hS_G : IsOpen S_G := isOpen_univ.prod hΩ
  let S_R : Set (ℝ × E × ℝ) := (univ : Set ℝ) ×ˢ Ω ×ˢ Ioo (-ε₀) ε₀
  have hS_R : IsOpen S_R := isOpen_univ.prod (hΩ.prod isOpen_Ioo)
  let Φ_G : ℝ × E → (E →L[ℝ] E) := fun p ↦
    fderiv ℝ (fun q : ℝ × E ↦ G q.1 q.2) p ∘L ContinuousLinearMap.inr ℝ ℝ E
  let Φ_R : ℝ × E × ℝ → (E →L[ℝ] E) := fun p ↦
    fderiv ℝ (fun q : ℝ × E × ℝ ↦ R q.1 q.2.1 q.2.2) p ∘L
      (ContinuousLinearMap.inr ℝ ℝ (E × ℝ) ∘L ContinuousLinearMap.inl ℝ E ℝ)
  have hΦ_G : ContDiffOn ℝ 1 Φ_G S_G := ((ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip
    (ContinuousLinearMap.inr ℝ ℝ E)).contDiff.comp_contDiffOn
      (hG.fderiv_of_isOpen hS_G (by norm_num))
  have hΦ_R : ContinuousOn Φ_R S_R :=
    (hR.continuousOn_fderiv_of_isOpen hS_R le_rfl).clm_comp continuousOn_const
  have hloc (t : ℝ) (_ : t ∈ Icc 0 T) : ∃ r > 0, ∃ (kG : ℝ) (lG : ℝ≥0) (kR : ℝ), r < ε₁ ∧
      ball a r ⊆ Ω ∧ LipschitzOnWith lG Φ_G (ball t r ×ˢ ball a r) ∧
      (∀ s ∈ ball t r, ∀ y ∈ ball a r, ‖Φ_G (s, y)‖ ≤ kG) ∧
      (∀ s ∈ ball t r, ∀ y ∈ ball a r, ∀ ε ∈ Ioo (-r) r, ‖Φ_R (s, y, ε)‖ ≤ kR) := by
    have hta : (t, a) ∈ S_G := ⟨mem_univ _, ha⟩
    have hΦ_at := hΦ_G.contDiffAt (hS_G.mem_nhds hta)
    obtain ⟨lG, U_lip, hU_lip, hΦ_lip⟩ := hΦ_at.exists_lipschitzOnWith
    have hta0 : (t, a, (0 : ℝ)) ∈ S_R :=
      ⟨mem_univ _, ha, neg_lt_zero.mpr (hε₁.trans_le hε₁₀), hε₁.trans_le hε₁₀⟩
    obtain ⟨r₁, hr₁, hr₁_b⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hS_G.mem_nhds hta)
      (Filter.inter_mem hU_lip (hΦ_at.continuousAt.norm.tendsto.eventually
        (eventually_le_nhds (lt_add_one _)))))
    obtain ⟨r₂, hr₂, hr₂_b⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hS_R.mem_nhds hta0)
      ((hΦ_R.continuousAt (hS_R.mem_nhds hta0)).norm.tendsto.eventually
        (eventually_le_nhds (lt_add_one _))))
    let r := min (ε₁ / 2) (min r₁ r₂); have hr_pos : 0 < r := lt_min (half_pos hε₁) (lt_min hr₁ hr₂)
    have hr1 : r ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hr2 : r ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
    have hmemG {s y} (hs : s ∈ ball t r) (hy : y ∈ ball a r) : (s, y) ∈ ball (t, a) r₁ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt ((Metric.mem_ball.mp hs).trans_le hr1) ((Metric.mem_ball.mp hy).trans_le hr1)
    refine ⟨r, hr_pos, ‖Φ_G (t, a)‖ + 1, lG, ‖Φ_R (t, a, 0)‖ + 1,
      (min_le_left _ _).trans_lt (half_lt_self hε₁),
      fun y hy ↦ (hr₁_b (hmemG (Metric.mem_ball_self hr_pos) hy)).1.2,
      hΦ_lip.mono fun p hp ↦ (hr₁_b (hmemG hp.1 hp.2)).2.1,
      fun s hs y hy ↦ (hr₁_b (hmemG hs hy)).2.2,
      fun s hs y hy ε hε ↦ (hr₂_b (Metric.mem_ball.mpr (by
        have hε_d : dist ε 0 < r₂ := by
          rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [hε.1], by linarith [hε.2]⟩
        rw [Prod.dist_eq, Prod.dist_eq]
        exact max_lt ((Metric.mem_ball.mp hs).trans_le hr2)
          (max_lt ((Metric.mem_ball.mp hy).trans_le hr2) hε_d)))).2⟩
  choose r hr_pos kG lG kR hr_ε₁ hr_sub hr_lip hr_kG hr_kR using
    fun t (ht : t ∈ Icc 0 T) ↦ hloc t ht
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover (fun t : Icc 0 T ↦ ball t.1 (r t.1 t.2))
    (fun _ ↦ isOpen_ball)
    fun t ht ↦ Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hr_pos t ht)⟩
  have hF_ne : F.Nonempty := by
    obtain ⟨t', ht'⟩ := Set.mem_iUnion.mp (hF ⟨le_rfl, hT.le⟩)
    exact ⟨t', (Set.mem_iUnion.mp ht').1⟩
  let ρ : ℝ := F.inf' hF_ne fun t ↦ r t.1 t.2
  have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff hF_ne).mpr fun t _ ↦ hr_pos t.1 t.2
  let t₀ := hF_ne.choose; have ht₀ : t₀ ∈ F := hF_ne.choose_spec
  let L_G_nn : ℝ≥0 := F.sup' hF_ne fun t ↦ lG t.1 t.2
  refine ⟨ρ, hρ_pos, ρ, ⟨hρ_pos, (Finset.inf'_le (fun t : Icc 0 T ↦ r t.1 t.2) ht₀).trans_lt
    (hr_ε₁ t₀.1 t₀.2)⟩, F.sup' hF_ne (fun t ↦ kG t.1 t.2),
    ((norm_nonneg _).trans (hr_kG t₀.1 t₀.2 t₀.1 (Metric.mem_ball_self (hr_pos _ _)) a
      (Metric.mem_ball_self (hr_pos _ _)))).trans
      (Finset.le_sup' (fun t : Icc 0 T ↦ kG t.1 t.2) ht₀),
    L_G_nn, L_G_nn.coe_nonneg, F.sup' hF_ne (fun t ↦ kR t.1 t.2),
    ((norm_nonneg _).trans (hr_kR t₀.1 t₀.2 t₀.1 (Metric.mem_ball_self (hr_pos _ _)) a
      (Metric.mem_ball_self (hr_pos _ _)) 0 ⟨neg_lt_zero.mpr (hr_pos _ _), hr_pos _ _⟩)).trans
      (Finset.le_sup' (fun t : Icc 0 T ↦ kR t.1 t.2) ht₀),
    (Metric.ball_subset_ball (Finset.inf'_le (fun t : Icc 0 T ↦ r t.1 t.2) ht₀)).trans
      (hr_sub t₀.1 t₀.2), fun t ht y hy ε hε ↦ ?_⟩
  obtain ⟨tᵢ, htᵢ⟩ := Set.mem_iUnion.mp (hF ht); obtain ⟨htᵢF, hti_ball⟩ := Set.mem_iUnion.mp htᵢ
  have hρ_le : ρ ≤ r tᵢ.1 tᵢ.2 := Finset.inf'_le (fun s : Icc 0 T ↦ r s.1 s.2) htᵢF
  have hy_i := Metric.ball_subset_ball hρ_le hy
  have hy_Ω := hr_sub tᵢ.1 tᵢ.2 hy_i
  have hε_i : ε ∈ Ioo (-(r tᵢ.1 tᵢ.2)) (r tᵢ.1 tᵢ.2) :=
    ⟨by linarith [hε.1, hρ_le], by linarith [hε.2, hρ_le]⟩
  have hlt := (hr_ε₁ tᵢ.1 tᵢ.2).trans_le hε₁₀
  refine ⟨?_, ?_, ?_⟩
  · rw [fderiv_slice_G_eq hΩ (hG.of_le one_le_two) hy_Ω]
    exact (hr_kG tᵢ.1 tᵢ.2 t hti_ball y hy_i).trans
      (Finset.le_sup' (fun s : Icc 0 T ↦ kG s.1 s.2) htᵢF)
  · rw [fderiv_slice_G_eq hΩ (hG.of_le one_le_two) hy_Ω,
      fderiv_slice_G_eq hΩ (hG.of_le one_le_two) ha]
    have hdist := (hr_lip tᵢ.1 tᵢ.2).dist_le_mul (t, y) ⟨hti_ball, hy_i⟩ (t, a)
      ⟨hti_ball, Metric.mem_ball_self (hr_pos tᵢ.1 tᵢ.2)⟩
    rw [dist_eq_norm, Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _)] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr (Finset.le_sup' (fun s : Icc 0 T ↦ lG s.1 s.2) htᵢF)) (norm_nonneg _))
  · rw [fderiv_slice_R_eq hΩ hR hy_Ω
      ⟨by linarith [hε_i.1, hlt], by linarith [hε_i.2, hlt]⟩]
    exact (hr_kR tᵢ.1 tᵢ.2 t hti_ball y hy_i ε hε_i).trans
      (Finset.le_sup' (fun s : Icc 0 T ↦ kR s.1 s.2) htᵢF)

private lemma norm_dysonSeries_sub_one_sub_term_one_le {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] {p : ℝ → B} (hp : Continuous p) {T R : ℝ}
    (hT : 0 ≤ T) (hR : ∀ s ∈ Icc 0 T, ‖p s‖ ≤ R) :
    ‖TauCeti.dysonSeries p T - 1 - TauCeti.dysonTerm p 1 T‖ ≤
      ‖(1 : B)‖ * (R * T) ^ 2 * Real.exp (R * T) := by
  have htail : HasSum (fun k ↦ TauCeti.dysonTerm p (k + 2) T)
      (TauCeti.dysonSeries p T - 1 - TauCeti.dysonTerm p 1 T) := by
    have h2 := (hasSum_nat_add_iff' 2).mpr (TauCeti.hasSum_dysonSeries hp T)
    rw [Finset.sum_range_succ, Finset.sum_range_one, TauCeti.dysonTerm_zero, ← sub_sub] at h2
    exact h2
  have hterm (k : ℕ) : ‖TauCeti.dysonTerm p (k + 2) T‖ ≤
      ‖(1 : B)‖ * (R * T) ^ 2 * ((R * T) ^ k / k !) := by
    have hfac : (k ! : ℝ) ≤ ((k + 2)! : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right k 2)
    have hnum : 0 ≤ ‖(1 : B)‖ * (R * T) ^ (k + 2) := mul_nonneg (norm_nonneg _)
      (pow_nonneg (mul_nonneg ((norm_nonneg _).trans (hR 0 ⟨le_rfl, hT⟩)) hT) _)
    refine (norm_dysonTerm_le_of_nonneg hT hR (k + 2) hT le_rfl).trans
      ((div_le_div_of_nonneg_left hnum (by positivity) hfac).trans_eq ?_)
    rw [add_comm k 2, pow_add]; ring
  have hmaj : Summable fun k : ℕ ↦ ‖(1 : B)‖ * (R * T) ^ 2 * ((R * T) ^ k / k !) :=
    (Real.summable_pow_div_factorial (R * T)).mul_left (‖(1 : B)‖ * (R * T) ^ 2)
  have hbd := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hmaj
  refine ((norm_tsum_le_tsum_norm hbd).trans' (by rw [htail.tsum_eq])).trans
    ((hbd.tsum_le_tsum hterm hmaj).trans_eq ?_)
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, mul_assoc]

/-- **Averaged Monodromy Asymptotic Expansion (Banach operator form)**. -/
theorem exists_norm_averagedMonodromyOp_sub_exp_le_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T ε₀ ε₁ C : ℝ} (hT : 0 < T) (hε₁ : 0 < ε₁) (hε₁₀ : ε₁ ≤ ε₀)
    {Ω : Set E} (hΩ : IsOpen Ω) {a : E} (ha : a ∈ Ω)
    {G : ℝ → E → E} (hG : ContDiffOn ℝ 2 (fun p : ℝ × E ↦ G p.1 p.2) (univ ×ˢ Ω))
    {R : ℝ → E → ℝ → E} (hR : ContDiffOn ℝ 2 (fun p : ℝ × E × ℝ ↦ R p.1 p.2.1 p.2.2)
      ((univ : Set ℝ) ×ˢ Ω ×ˢ Ioo (-ε₀) ε₀))
    {x : ℝ → ℝ → E} (hx_cont : ∀ ε ∈ Ioo (-ε₁) ε₁, Continuous fun t ↦ x t ε)
    (hx_mem : ∀ ε ∈ Ioo (-ε₁) ε₁, ∀ t, x t ε ∈ Ω)
    (hx_bound : ∀ ε ∈ Ioo (-ε₁) ε₁, ∀ t ∈ Icc 0 T, ‖x t ε - a‖ ≤ C * |ε|) :
    ∃ ε₂ ∈ Ioo 0 ε₁, ∃ M > 0, ∀ ε ∈ Ioo (-ε₂) ε₂,
      ‖averagedMonodromyOp G R x T ε - ContinuousLinearMap.id ℝ E -
          (ε * T) • fderiv ℝ (averagedVectorField T G) a‖ ≤ M * ε ^ 2 ∧
        ‖averagedMonodromyOp G R x T ε -
          NormedSpace.exp ((ε * T) • fderiv ℝ (averagedVectorField T G) a)‖ ≤ M * ε ^ 2 := by
  obtain ⟨ρ, hρ_pos, δ₀, ⟨hδ₀_pos, hδ₀_lt⟩, K_G, hK_G, L_G, hL_G, K_R, hK_R, _, hbd⟩ :=
    exists_local_fderiv_bounds hT hε₁ hε₁₀ hΩ ha hG (hR.of_le one_le_two)
  let Cpos : ℝ := max C 1; have hCpos : 0 < Cpos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε₂ : ℝ := min (δ₀ / 2) (ρ / (2 * Cpos))
  have hε₂_pos : 0 < ε₂ := lt_min (half_pos hδ₀_pos) (div_pos hρ_pos (by positivity))
  have hε₂_lt_δ₀ : ε₂ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
  let α : ℝ := K_G + ε₂ * K_R
  have hα_nonneg : 0 ≤ α := add_nonneg hK_G (mul_nonneg hε₂_pos.le hK_R)
  let Dg : E →L[ℝ] E := fderiv ℝ (averagedVectorField T G) a
  let M₁ : ℝ := (α * T) ^ 2 * Real.exp (α * ε₂ * T) + T * L_G * max C 0 + T * K_R
  let M₂ : ℝ := T ^ 2 * ‖Dg‖ ^ 2 * Real.exp (ε₂ * T * ‖Dg‖)
  let M : ℝ := M₁ + M₂ + 1; have : 0 ≤ M₁ := by positivity
  have hM₂_nonneg : 0 ≤ M₂ := by positivity
  refine ⟨ε₂, ⟨hε₂_pos, hε₂_lt_δ₀.trans hδ₀_lt⟩, M, by positivity, fun ε hε ↦ ?_⟩
  have hε_abs : |ε| < ε₂ := abs_lt.mpr hε
  have hε_δ₀ : ε ∈ Ioo (-δ₀) δ₀ := ⟨by linarith [hε.1, hε₂_lt_δ₀], by linarith [hε.2, hε₂_lt_δ₀]⟩
  have hε_ε₁ : ε ∈ Ioo (-ε₁) ε₁ := ⟨by linarith [hε_δ₀.1, hδ₀_lt], by linarith [hε_δ₀.2, hδ₀_lt]⟩
  have hε_ε₀ : ε ∈ Ioo (-ε₀) ε₀ := ⟨by linarith [hε_ε₁.1, hε₁₀], by linarith [hε_ε₁.2, hε₁₀]⟩
  have hx_ball : ∀ t ∈ Icc 0 T, x t ε ∈ ball a ρ := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    have hlt : Cpos * |ε| < ρ := by
      have h1 := mul_lt_mul_of_pos_left (hε_abs.trans_le (min_le_right _ _)) hCpos
      have h2 : Cpos * (ρ / (2 * Cpos)) = ρ / 2 := by field_simp
      linarith
    exact ((hx_bound ε hε_ε₁ t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (abs_nonneg ε))).trans_lt hlt
  let A : ℝ → (E →L[ℝ] E) := averagedVariationalGenerator G R x ε
  have hA_cont := continuous_averagedVariationalGenerator hΩ (hG.of_le one_le_two)
    (hR.of_le one_le_two) hε_ε₀ (hx_cont ε hε_ε₁) (hx_mem ε hε_ε₁)
  have hA_bound : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ α * |ε| := fun t ht ↦ by
    obtain ⟨hG_bd, -, hR_bd⟩ := hbd t ht (x t ε) (hx_ball t ht) ε hε_δ₀
    have hε2 : ε ^ 2 ≤ |ε| * ε₂ := by
      rw [← sq_abs ε, sq]; exact mul_le_mul_of_nonneg_left hε_abs.le (abs_nonneg _)
    calc ‖A t‖ ≤ |ε| * ‖fderiv ℝ (G t) (x t ε)‖ + ε ^ 2 * ‖fderiv ℝ (fun y ↦ R t y ε) (x t ε)‖ :=
        (norm_add_le _ _).trans (by simp [norm_smul, Real.norm_eq_abs])
      _ ≤ |ε| * K_G + (|ε| * ε₂) * K_R := add_le_add
        (mul_le_mul_of_nonneg_left hG_bd (abs_nonneg _))
        (mul_le_mul hε2 hR_bd (norm_nonneg _) (by positivity))
      _ = α * |ε| := by simp only [α]; ring
  let p : ℝ → (E →L[ℝ] E)ᵐᵒᵖ := fun s ↦ MulOpposite.op (A s)
  have hcomm : (∫ s in (0 : ℝ)..T, MulOpposite.op (A s)) =
      MulOpposite.op (∫ s in (0 : ℝ)..T, A s) :=
    (MulOpposite.opLinearIsometryEquiv ℝ (E →L[ℝ] E)).toLinearIsometry.intervalIntegral_comp_comm A
  have hterm1 : MulOpposite.unop (TauCeti.dysonTerm p 1 T) = ∫ s in (0 : ℝ)..T, A s := by
    rw [TauCeti.dysonTerm_succ]; simp only [TauCeti.dysonTerm_zero, one_mul, p]
    rw [hcomm, MulOpposite.unop_op]
  have hΦ_eq : averagedMonodromyOp G R x T ε - ContinuousLinearMap.id ℝ E =
      (∫ s in (0 : ℝ)..T, A s) +
        MulOpposite.unop (TauCeti.dysonSeries p T - 1 - TauCeti.dysonTerm p 1 T) := by
    rw [averagedMonodromyOp_def, averagedVariationalOp_def,
      ← MulOpposite.unop_op (TauCeti.dysonSeriesLeft A T), TauCeti.op_dysonSeriesLeft]
    change MulOpposite.unop (TauCeti.dysonSeries p T) - MulOpposite.unop (1 : (E →L[ℝ] E)ᵐᵒᵖ) = _
    rw [← MulOpposite.unop_sub, ← hterm1, ← MulOpposite.unop_add]; congr 1; abel
  have htail_norm : ‖TauCeti.dysonSeries p T - 1 - TauCeti.dysonTerm p 1 T‖ ≤
      ((α * T) ^ 2 * Real.exp (α * ε₂ * T)) * ε ^ 2 := by
    have hbd_p := norm_dysonSeries_sub_one_sub_term_one_le (MulOpposite.continuous_op.comp hA_cont)
      hT.le (fun s hs ↦ by
        simpa only [p, Function.comp_apply, MulOpposite.norm_op] using hA_bound s hs)
    have h1_le : ‖(1 : (E →L[ℝ] E)ᵐᵒᵖ)‖ ≤ 1 := by
      change ‖MulOpposite.op (ContinuousLinearMap.id ℝ E)‖ ≤ 1
      rw [MulOpposite.norm_op]; exact ContinuousLinearMap.norm_id_le
    have hexp_le : Real.exp (α * |ε| * T) ≤ Real.exp (α * ε₂ * T) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε_abs.le hα_nonneg) hT.le)
    calc ‖TauCeti.dysonSeries p T - 1 - TauCeti.dysonTerm p 1 T‖
        ≤ ‖(1 : (E →L[ℝ] E)ᵐᵒᵖ)‖ * (α * |ε| * T) ^ 2 * Real.exp (α * |ε| * T) := hbd_p
      _ ≤ 1 * (α * |ε| * T) ^ 2 * Real.exp (α * ε₂ * T) := by gcongr
      _ = ((α * T) ^ 2 * Real.exp (α * ε₂ * T)) * ε ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs]; ring
  have hG_cont :=
    continuous_fderiv_slice_G hΩ (hG.of_le one_le_two) (hx_cont ε hε_ε₁) (hx_mem ε hε_ε₁)
  have hGa_cont := continuous_fderiv_slice_G hΩ (hG.of_le one_le_two) continuous_const (fun _ ↦ ha)
  have hR_cont := continuous_fderiv_slice_R hΩ (hR.of_le one_le_two) (hx_cont ε hε_ε₁)
    (hx_mem ε hε_ε₁) hε_ε₀
  have hDg_eq : (ε * T) • Dg = ε • ∫ s in (0 : ℝ)..T, fderiv ℝ (G s) a := by
    rw [show Dg = T⁻¹ • ∫ s in (0 : ℝ)..T, fderiv ℝ (G s) a from
      fderiv_averagedVectorField hT hΩ ha (hG.of_le one_le_two), smul_smul, mul_assoc,
      mul_inv_cancel₀ hT.ne', mul_one]
  have hintA : (∫ s in (0 : ℝ)..T, A s) - (ε * T) • Dg =
      ε • (∫ s in (0 : ℝ)..T, fderiv ℝ (G s) (x s ε) - fderiv ℝ (G s) a) +
        ε ^ 2 • (∫ s in (0 : ℝ)..T, fderiv ℝ (fun y ↦ R s y ε) (x s ε)) := by
    have h1 : IntervalIntegrable (fun s ↦ ε • fderiv ℝ (G s) (x s ε)) volume 0 T :=
      (hG_cont.const_smul ε).intervalIntegrable 0 T
    have h2 : IntervalIntegrable (fun s ↦ ε ^ 2 • fderiv ℝ (fun y ↦ R s y ε) (x s ε)) volume 0 T :=
      (hR_cont.const_smul (ε ^ 2)).intervalIntegrable 0 T
    have hA_split : ∫ s in (0 : ℝ)..T, A s = ε • (∫ s in (0 : ℝ)..T, fderiv ℝ (G s) (x s ε)) +
        ε ^ 2 • (∫ s in (0 : ℝ)..T, fderiv ℝ (fun y ↦ R s y ε) (x s ε)) := by
      simp only [A, averagedVariationalGenerator]
      rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_smul,
        intervalIntegral.integral_smul]
    rw [hA_split, hDg_eq, add_sub_right_comm, ← smul_sub, ← intervalIntegral.integral_sub
      (hG_cont.intervalIntegrable 0 T) (hGa_cont.intervalIntegrable 0 T)]
  have hG_diff_int : ‖∫ s in (0 : ℝ)..T, fderiv ℝ (G s) (x s ε) - fderiv ℝ (G s) a‖ ≤
      T * (L_G * (max C 0 * |ε|)) :=
    (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      rw [uIoc_of_le hT.le] at hs
      exact (hbd s ⟨hs.1.le, hs.2⟩ (x s ε) (hx_ball s ⟨hs.1.le, hs.2⟩) ε hε_δ₀).2.1.trans
        (mul_le_mul_of_nonneg_left ((hx_bound ε hε_ε₁ s ⟨hs.1.le, hs.2⟩).trans
          (mul_le_mul_of_nonneg_right (le_max_left C 0) (abs_nonneg ε))) hL_G)).trans_eq
      (by rw [sub_zero, abs_of_pos hT]; ring)
  have hR_int : ‖∫ s in (0 : ℝ)..T, fderiv ℝ (fun y ↦ R s y ε) (x s ε)‖ ≤ T * K_R :=
    (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      rw [uIoc_of_le hT.le] at hs
      exact (hbd s ⟨hs.1.le, hs.2⟩ (x s ε) (hx_ball s ⟨hs.1.le, hs.2⟩) ε hε_δ₀).2.2).trans_eq
      (by rw [sub_zero, abs_of_pos hT, mul_comm])
  have hbound1 : ‖averagedMonodromyOp G R x T ε - ContinuousLinearMap.id ℝ E - (ε * T) • Dg‖ ≤
      M₁ * ε ^ 2 := by
    rw [show averagedMonodromyOp G R x T ε - ContinuousLinearMap.id ℝ E - (ε * T) • Dg =
      ((∫ s in (0 : ℝ)..T, A s) - (ε * T) • Dg) +
        MulOpposite.unop (TauCeti.dysonSeries p T - 1 - TauCeti.dysonTerm p 1 T) by
      rw [hΦ_eq]; abel, hintA]
    calc ‖ε • (∫ s in (0 : ℝ)..T, fderiv ℝ (G s) (x s ε) - fderiv ℝ (G s) a) +
          ε ^ 2 • (∫ s in (0 : ℝ)..T, fderiv ℝ (fun y ↦ R s y ε) (x s ε)) +
          MulOpposite.unop (TauCeti.dysonSeries p T - 1 - TauCeti.dysonTerm p 1 T)‖
        ≤ |ε| * (T * (L_G * (max C 0 * |ε|))) + ε ^ 2 * (T * K_R) +
            ((α * T) ^ 2 * Real.exp (α * ε₂ * T)) * ε ^ 2 := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add ?_ ?_)) ?_)
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left hG_diff_int (abs_nonneg _)
          · rw [norm_smul, Real.norm_eq_abs, abs_sq]
            exact mul_le_mul_of_nonneg_left hR_int (sq_nonneg _)
          · simpa only [MulOpposite.norm_unop] using htail_norm
      _ = M₁ * ε ^ 2 := by simp only [M₁, ← sq_abs ε, sq]; ring
  have hexp_bd : ‖NormedSpace.exp ((ε * T) • Dg) - ContinuousLinearMap.id ℝ E - (ε * T) • Dg‖ ≤
      M₂ * ε ^ 2 := by
    have hz : ‖(ε * T) • Dg‖ ≤ ε₂ * T * ‖Dg‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hT]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε_abs.le hT.le) (norm_nonneg _)
    refine (norm_exp_sub_one_sub_le hz).trans_eq ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hT, mul_pow, mul_pow, sq_abs]
    simp only [M₂]; ring
  refine ⟨hbound1.trans (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (sq_nonneg _)),
    ?_⟩
  rw [show averagedMonodromyOp G R x T ε - NormedSpace.exp ((ε * T) • Dg) =
    (averagedMonodromyOp G R x T ε - ContinuousLinearMap.id ℝ E - (ε * T) • Dg) -
      (NormedSpace.exp ((ε * T) • Dg) - ContinuousLinearMap.id ℝ E - (ε * T) • Dg) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add hbound1 hexp_bd).trans (by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (sq_nonneg _)))

section MatrixMonodromyAsymptotics
open scoped Matrix.Norms.Operator

private lemma toEuclideanCLM_exp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp A) =
      NormedSpace.exp (Matrix.toEuclideanCLM (𝕜 := ℝ) A) :=
  NormedSpace.map_exp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
    Matrix.continuous_toEuclideanCLM A

private lemma abs_apply_le_norm_toEuclideanCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : |A i j| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by
  let ej := EuclideanSpace.basisFun (Fin n) ℝ j
  have hval : (Matrix.toEuclideanCLM (𝕜 := ℝ) A ej).ofLp i = A i j := by
    have hej : ej.ofLp = Pi.single j 1 := by ext k; simp [ej, Pi.single_apply, eq_comm]
    rw [Matrix.ofLp_toEuclideanCLM, hej, Matrix.mulVec_single_one]; rfl
  calc |A i j| = ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) A ej).ofLp i‖ := by rw [hval, Real.norm_eq_abs]
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A ej‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖ej‖ := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm ej
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by
      rw [(EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one j, mul_one]

private lemma linfty_opNorm_le_nat_mul_of_abs_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {r : ℝ} (hr : 0 ≤ r) (hA : ∀ i j, |A i j| ≤ r) : ‖A‖ ≤ (n : ℝ) * r := by
  rw [Matrix.linfty_opNorm_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Finset.univ_eq_empty]
  · let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hsup : (Finset.univ.sup fun i : Fin n ↦ ∑ j : Fin n, ‖A i j‖₊ : ℝ≥0) ≤
        ⟨(n : ℝ) * r, by positivity⟩ :=
      Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.mp (by
        calc ((∑ j : Fin n, ‖A i j‖₊ : ℝ≥0) : ℝ) = ∑ j : Fin n, |A i j| := by
              simp [NNReal.coe_sum, Real.norm_eq_abs]
          _ ≤ ∑ _j : Fin n, r := Finset.sum_le_sum fun j _ ↦ hA i j
          _ = ((⟨(n : ℝ) * r, by positivity⟩ : ℝ≥0) : ℝ) := by simp)
    exact_mod_cast hsup

/-- **Averaged Monodromy Asymptotic Expansion (Euclidean matrix operator-norm form)**. -/
theorem exists_norm_averagedMonodromyMatrix_sub_exp_le_sq {n : ℕ}
    {T ε₀ ε₁ C : ℝ} (hT : 0 < T) (hε₁ : 0 < ε₁) (hε₁₀ : ε₁ ≤ ε₀)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Ω)
    {G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hG : ContDiffOn ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ G p.1 p.2) (univ ×ˢ Ω))
    {R : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hR : ContDiffOn ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ R p.1 p.2.1 p.2.2)
      ((univ : Set ℝ) ×ˢ Ω ×ˢ Ioo (-ε₀) ε₀))
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_cont : ∀ ε ∈ Ioo (-ε₁) ε₁, Continuous fun t ↦ x t ε)
    (hx_mem : ∀ ε ∈ Ioo (-ε₁) ε₁, ∀ t, x t ε ∈ Ω)
    (hx_bound : ∀ ε ∈ Ioo (-ε₁) ε₁, ∀ t ∈ Icc 0 T, ‖x t ε - a‖ ≤ C * |ε|) :
    ∃ ε₂ ∈ Ioo 0 ε₁, ∃ M > 0, ∀ ε ∈ Ioo (-ε₂) ε₂,
      let J : Matrix (Fin n) (Fin n) ℝ :=
        LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          (fderiv ℝ (averagedVectorField T G) a).toLinearMap
      ‖averagedMonodromyMatrix G R x T ε - 1 - (ε * T) • J‖ ≤ M * ε ^ 2 ∧
        ‖averagedMonodromyMatrix G R x T ε - NormedSpace.exp ((ε * T) • J)‖ ≤ M * ε ^ 2 := by
  obtain ⟨ε₂, hε₂, M₀, hM₀, hbound⟩ :=
    exists_norm_averagedMonodromyOp_sub_exp_le_sq hT hε₁ hε₁₀ hΩ ha hG hR hx_cont hx_mem hx_bound
  refine ⟨ε₂, hε₂, (max 1 (n : ℝ)) * M₀, by positivity, fun ε hε ↦ ?_⟩; dsimp only
  set J : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (fderiv ℝ (averagedVectorField T G) a).toLinearMap
  have hε_ε₁ : ε ∈ Ioo (-ε₁) ε₁ := ⟨by linarith [hε.1, hε₂.2], by linarith [hε.2, hε₂.2]⟩
  have hclm_Φ := toEuclideanCLM_averagedMonodromyMatrix (continuous_averagedVariationalGenerator hΩ
    (hG.of_le one_le_two) (hR.of_le one_le_two) ⟨by linarith [hε_ε₁.1, hε₁₀],
      by linarith [hε_ε₁.2, hε₁₀]⟩ (hx_cont ε hε_ε₁) (hx_mem ε hε_ε₁)) T
  have hclm_J : Matrix.toEuclideanCLM (𝕜 := ℝ) J = fderiv ℝ (averagedVectorField T G) a :=
    toEuclideanCLM_toMatrix_basisFun _
  have hclm_1 : Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :=
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).map_one
  have hstep (D : Matrix (Fin n) (Fin n) ℝ) (hD : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D‖ ≤ M₀ * ε ^ 2) :
      ‖D‖ ≤ max 1 (n : ℝ) * M₀ * ε ^ 2 :=
    (linfty_opNorm_le_nat_mul_of_abs_le (norm_nonneg _) (abs_apply_le_norm_toEuclideanCLM D)).trans
      ((mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (n : ℝ)) hM₀.le) (sq_nonneg _)))
  refine ⟨hstep _ (by simpa [map_sub, map_smul, hclm_Φ, hclm_1, hclm_J] using (hbound ε hε).1),
    hstep _ (by simpa [map_sub, toEuclideanCLM_exp, map_smul, hclm_Φ, hclm_J] using
      (hbound ε hε).2)⟩

end MatrixMonodromyAsymptotics

/-- **Averaged Monodromy Asymptotic Expansion (entrywise form)**. -/
theorem exists_abs_averagedMonodromyMatrix_sub_exp_le_sq {n : ℕ}
    {T ε₀ ε₁ C : ℝ} (hT : 0 < T) (hε₁ : 0 < ε₁) (hε₁₀ : ε₁ ≤ ε₀)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Ω)
    {G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hG : ContDiffOn ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ G p.1 p.2) (univ ×ˢ Ω))
    {R : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hR : ContDiffOn ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ R p.1 p.2.1 p.2.2)
      ((univ : Set ℝ) ×ˢ Ω ×ˢ Ioo (-ε₀) ε₀))
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_cont : ∀ ε ∈ Ioo (-ε₁) ε₁, Continuous fun t ↦ x t ε)
    (hx_mem : ∀ ε ∈ Ioo (-ε₁) ε₁, ∀ t, x t ε ∈ Ω)
    (hx_bound : ∀ ε ∈ Ioo (-ε₁) ε₁, ∀ t ∈ Icc 0 T, ‖x t ε - a‖ ≤ C * |ε|) :
    ∃ ε₂ ∈ Ioo 0 ε₁, ∃ M > 0, ∀ ε ∈ Ioo (-ε₂) ε₂, ∀ i j : Fin n,
      let J : Matrix (Fin n) (Fin n) ℝ :=
        LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          (fderiv ℝ (averagedVectorField T G) a).toLinearMap
      |(averagedMonodromyMatrix G R x T ε - 1 - (ε * T) • J) i j| ≤ M * ε ^ 2 ∧
        |(averagedMonodromyMatrix G R x T ε - NormedSpace.exp ((ε * T) • J)) i j| ≤
          M * ε ^ 2 := by
  open Matrix.Norms.Operator in
  obtain ⟨ε₂, hε₂, M, hM, hbd⟩ := exists_norm_averagedMonodromyMatrix_sub_exp_le_sq
    hT hε₁ hε₁₀ hΩ ha hG hR hx_cont hx_mem hx_bound
  exact ⟨ε₂, hε₂, M, hM, fun ε hε i j ↦ ⟨(Matrix.norm_apply_le_linfty_opNorm _ i j).trans
    (hbd ε hε).1, (Matrix.norm_apply_le_linfty_opNorm _ i j).trans (hbd ε hε).2⟩⟩

/-- Combined periodic averaging and monodromy asymptotics corollary. -/
theorem exists_periodic_orbit_with_averagedMonodromy_asymptotics
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T ε₀ : ℝ} (hT : 0 < T) (hε₀ : 0 < ε₀) {Ω : Set E} (hΩ : IsOpen Ω) {a : E} (ha : a ∈ Ω)
    {G : ℝ → E → E} (hG : ContDiffOn ℝ 2 (fun p : ℝ × E ↦ G p.1 p.2) (univ ×ˢ Ω))
    {R : ℝ → E → ℝ → E} (hR : ContDiffOn ℝ 2 (fun p : ℝ × E × ℝ ↦ R p.1 p.2.1 p.2.2)
      ((univ : Set ℝ) ×ˢ Ω ×ˢ Ioo (-ε₀) ε₀))
    (hG_per : ∀ t x, G (t + T) x = G t x) (hR_per : ∀ t x ε, R (t + T) x ε = R t x ε)
    (havg : averagedVectorField T G a = 0)
    (hinv : (fderiv ℝ (averagedVectorField T G) a).IsInvertible) :
    ∃ ε₂ ∈ Ioo 0 ε₀, ∃ x : ℝ → ℝ → E, ∃ M > 0,
      (∀ ε ∈ Ioo (-ε₂) ε₂, Function.Periodic (fun t ↦ x t ε) T) ∧
      (∀ ε ∈ Ioo (-ε₂) ε₂, ∀ t, x t ε ∈ Ω) ∧
      (∀ ε ∈ Ioo (-ε₂) ε₂, ∀ t,
        HasDerivAt (fun s ↦ x s ε) (ε • G t (x t ε) + ε ^ 2 • R t (x t ε) ε) t) ∧
      (∀ ε ∈ Ioo (-ε₂) ε₂,
        ‖averagedMonodromyOp G R x T ε - ContinuousLinearMap.id ℝ E -
            (ε * T) • fderiv ℝ (averagedVectorField T G) a‖ ≤ M * ε ^ 2 ∧
          ‖averagedMonodromyOp G R x T ε -
            NormedSpace.exp ((ε * T) • fderiv ℝ (averagedVectorField T G) a)‖ ≤ M * ε ^ 2) := by
  obtain ⟨ε₁, hε₁, x, hper, hmem, hderiv, _, _, ⟨C, _, hbound⟩, _, _⟩ :=
    exists_periodic_orbit_firstOrderAveraging hT hε₀ hΩ ha hG hR hG_per hR_per havg hinv
  obtain ⟨ε₂, hε₂, M, hM, hmono⟩ := exists_norm_averagedMonodromyOp_sub_exp_le_sq hT hε₁.1 hε₁.2.le
    hΩ ha hG hR (fun ε hε ↦ continuous_iff_continuousAt.mpr fun t ↦ (hderiv ε hε t).continuousAt)
    hmem (fun ε hε t _ ↦ hbound ε hε t)
  exact ⟨ε₂, ⟨hε₂.1, hε₂.2.trans hε₁.2⟩, x, M, hM,
    fun ε hε ↦ hper ε ⟨by linarith [hε.1, hε₂.2], by linarith [hε.2, hε₂.2]⟩,
    fun ε hε ↦ hmem ε ⟨by linarith [hε.1, hε₂.2], by linarith [hε.2, hε₂.2]⟩,
    fun ε hε ↦ hderiv ε ⟨by linarith [hε.1, hε₂.2], by linarith [hε.2, hε₂.2]⟩, hmono⟩

end MonodromyAsymptotics

/-! ## Section 3: Characteristic Multiplier Asymptotics and Non-Unit Multipliers -/

section MultiplierAsymptotics
open scoped Matrix.Norms.Operator

/-- The **rescaled monodromy perturbation matrix** `B(ε) = (ε * T)⁻¹ • (Φ ε - 1)` for `ε ≠ 0`
and `B(0) = J`. -/
noncomputable def rescaledMonodromyMatrix {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) (T ε : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if ε = 0 then J else (ε * T)⁻¹ • (Φ ε - 1)

/-- Defining equality for `PaperLib.Dynamics.rescaledMonodromyMatrix`. -/
theorem rescaledMonodromyMatrix_def {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) (T ε : ℝ) :
    rescaledMonodromyMatrix J Φ T ε = if ε = 0 then J else (ε * T)⁻¹ • (Φ ε - 1) := by
  rw [rescaledMonodromyMatrix]

/-- At `ε = 0`, `PaperLib.Dynamics.rescaledMonodromyMatrix` equals `J`. -/
@[simp, grind =] theorem rescaledMonodromyMatrix_zero {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) :
    rescaledMonodromyMatrix J Φ T 0 = J := by simp [rescaledMonodromyMatrix]

/-- For `ε ≠ 0`, `PaperLib.Dynamics.rescaledMonodromyMatrix` equals `(ε * T)⁻¹ • (Φ ε - 1)`. -/
theorem rescaledMonodromyMatrix_of_ne_zero {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    rescaledMonodromyMatrix J Φ T ε = (ε * T)⁻¹ • (Φ ε - 1) := by simp [rescaledMonodromyMatrix, hε]

/-- Operator-norm proximity `‖B(ε) - J‖ ≤ (M / T) * |ε|` for
`PaperLib.Dynamics.rescaledMonodromyMatrix`. -/
theorem rescaledMonodromyMatrix_norm_sub_le {n : ℕ} {T ε₂ M : ℝ} (hT : 0 < T)
    {J : Matrix (Fin n) (Fin n) ℝ} {Φ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hΦ : ∀ ε ∈ Ioo (-ε₂) ε₂, ‖Φ ε - 1 - (ε * T) • J‖ ≤ M * ε ^ 2)
    {ε : ℝ} (hε : ε ∈ Ioo (-ε₂) ε₂) : ‖rescaledMonodromyMatrix J Φ T ε - J‖ ≤ (M / T) * |ε| := by
  by_cases h0 : ε = 0
  · subst h0; simp
  · rw [rescaledMonodromyMatrix_of_ne_zero J Φ T h0, show (ε * T)⁻¹ • (Φ ε - 1) - J =
      (ε * T)⁻¹ • (Φ ε - 1 - (ε * T) • J) by ext i j; simp; field_simp [mul_ne_zero h0 hT.ne'],
      norm_smul, Real.norm_eq_abs, abs_inv, abs_mul, abs_of_pos hT]
    refine (mul_le_mul_of_nonneg_left (hΦ ε hε) (by positivity)).trans_eq ?_
    rw [← sq_abs ε, sq]; field_simp [abs_ne_zero.mpr h0, hT.ne']

/-- Entrywise proximity `|(B(ε) - J) i j| ≤ (M / T) * |ε|`. -/
theorem rescaledMonodromyMatrix_abs_sub_le {n : ℕ} {T ε₂ M : ℝ} (hT : 0 < T)
    {J : Matrix (Fin n) (Fin n) ℝ} {Φ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hΦ : ∀ ε ∈ Ioo (-ε₂) ε₂, ∀ i j : Fin n, |(Φ ε - 1 - (ε * T) • J) i j| ≤ M * ε ^ 2)
    {ε : ℝ} (hε : ε ∈ Ioo (-ε₂) ε₂) (i j : Fin n) :
    |(rescaledMonodromyMatrix J Φ T ε - J) i j| ≤ (M / T) * |ε| := by
  by_cases h0 : ε = 0
  · subst h0; simp
  · rw [rescaledMonodromyMatrix_of_ne_zero J Φ T h0, show ((ε * T)⁻¹ • (Φ ε - 1) - J) i j =
      (ε * T)⁻¹ * (Φ ε - 1 - (ε * T) • J) i j by simp; field_simp [mul_ne_zero h0 hT.ne'],
      abs_mul, abs_inv, abs_mul, abs_of_pos hT]
    refine (mul_le_mul_of_nonneg_left (hΦ ε hε i j) (by positivity)).trans_eq ?_
    rw [← sq_abs ε, sq]; field_simp [abs_ne_zero.mpr h0, hT.ne']

/-- Determinant scaling identity between `Φ ε` at `1 + (ε * T) * lam` and `B ε` at `lam`. -/
theorem det_smul_one_sub_rescaledMonodromyMatrix {n : ℕ} {T : ℝ} (hT : T ≠ 0)
    (J : Matrix (Fin n) (Fin n) ℝ) (Φ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (lam : ℂ) :
    ((1 + Complex.ofReal (ε * T) * lam) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        (Φ ε).map (algebraMap ℝ ℂ)).det =
      (Complex.ofReal (ε * T)) ^ n * (lam • (1 : Matrix (Fin n) (Fin n) ℂ) -
        (rescaledMonodromyMatrix J Φ T ε).map (algebraMap ℝ ℂ)).det := by
  have hmat : (1 + Complex.ofReal (ε * T) * lam) • (1 : Matrix (Fin n) (Fin n) ℂ) -
      (Φ ε).map (algebraMap ℝ ℂ) = Complex.ofReal (ε * T) •
        (lam • (1 : Matrix (Fin n) (Fin n) ℂ) -
          (rescaledMonodromyMatrix J Φ T ε).map (algebraMap ℝ ℂ)) := by
    rw [rescaledMonodromyMatrix_of_ne_zero J Φ T hε]; ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, smul_eq_mul,
      Complex.ofReal_mul]
    by_cases hij : i = j <;> simp [hij]
    · field_simp [Complex.ofReal_ne_zero.mpr hε, Complex.ofReal_ne_zero.mpr hT]; ring
    · field_simp [Complex.ofReal_ne_zero.mpr hε, Complex.ofReal_ne_zero.mpr hT]
  rw [hmat, Matrix.det_smul, Fintype.card_fin]

/-- Rescaled spectral correspondence for `ε ≠ 0`. -/
theorem isCharacteristicMultiplier_iff_rescaledMonodromyMatrix {n : ℕ} {T : ℝ} (hT : T ≠ 0)
    (J : Matrix (Fin n) (Fin n) ℝ) (Φ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (lam : ℂ) :
    IsCharacteristicMultiplier (Φ ε) (1 + Complex.ofReal (ε * T) * lam) ↔
      IsCharacteristicMultiplier (rescaledMonodromyMatrix J Φ T ε) lam := by
  rw [isCharacteristicMultiplier_iff_det_smul_one_sub_eq_zero,
    isCharacteristicMultiplier_iff_det_smul_one_sub_eq_zero,
    det_smul_one_sub_rescaledMonodromyMatrix hT J Φ hε lam, mul_eq_zero]
  simp [hε, hT]

/-- **Unconditional non-unit multipliers**: if `J.det ≠ 0`, then on a punctured neighborhood of `0`,
`det (1 - Φ ε) ≠ 0` and `1` is not a characteristic multiplier of `Φ ε`. -/
theorem exists_det_one_sub_ne_zero_of_det_ne_zero {n : ℕ} {T ε₂ M : ℝ}
    (hT : 0 < T) (hε₂ : 0 < ε₂) {J : Matrix (Fin n) (Fin n) ℝ} (hdet : J.det ≠ 0)
    {Φ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hΦ : ∀ ε ∈ Ioo (-ε₂) ε₂, ‖Φ ε - 1 - (ε * T) • J‖ ≤ M * ε ^ 2) :
    ∃ ε_star ∈ Ioo 0 ε₂, ∀ ε ∈ Ioo (-ε_star) ε_star, ε ≠ 0 →
      (1 - Φ ε).det ≠ 0 ∧ ¬ IsCharacteristicMultiplier (Φ ε) 1 := by
  let B := rescaledMonodromyMatrix J Φ T
  have hB_ent : Tendsto (fun ε i j ↦ B ε i j) (𝓝 (0 : ℝ)) (𝓝 (fun i j ↦ J i j)) := by
    rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero, abs_zero] using (continuous_abs.tendsto (0 : ℝ)).const_mul (M / T))
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε₂) hε₂] with ε hε
    exact (Matrix.norm_apply_le_linfty_opNorm (B ε - J) i j).trans
      (rescaledMonodromyMatrix_norm_sub_le hT hΦ hε)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (((Continuous.matrix_det
    continuous_id).continuousAt.tendsto.comp ((Continuous.matrixOf
      continuous_id).continuousAt.tendsto.comp hB_ent)).eventually (isOpen_ne.mem_nhds hdet))
  refine ⟨min (δ / 2) (ε₂ / 2), ⟨lt_min (half_pos hδ_pos) (half_pos hε₂),
    (min_le_right _ _).trans_lt (half_lt_self hε₂)⟩, fun ε hε hε0 ↦ ?_⟩
  have hε_δ : ε ∈ ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have hlt := (min_le_left (δ / 2) (ε₂ / 2)).trans_lt (half_lt_self hδ_pos)
    exact ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have hnot_cm : ¬ IsCharacteristicMultiplier (Φ ε) 1 := by
    rw [show (1 : ℂ) = 1 + Complex.ofReal (ε * T) * 0 by simp,
      isCharacteristicMultiplier_iff_rescaledMonodromyMatrix hT.ne' J Φ hε0 0,
      isCharacteristicMultiplier_iff_det_smul_one_sub_eq_zero, zero_smul, zero_sub,
      Matrix.det_neg, mul_eq_zero]
    have hdetB : ((B ε).map (algebraMap ℝ ℂ)).det = algebraMap ℝ ℂ (B ε).det :=
      (RingHom.map_det (algebraMap ℝ ℂ) (B ε)).symm
    change ¬ (_ = 0 ∨ ((B ε).map (algebraMap ℝ ℂ)).det = 0)
    rw [hdetB, map_eq_zero, or_iff_right (pow_ne_zero _ (by norm_num))]
    exact hδ_ball hε_δ
  refine ⟨fun h1det ↦ hnot_cm ?_, hnot_cm⟩
  have hdet1 : ((1 - Φ ε).map (algebraMap ℝ ℂ)).det = algebraMap ℝ ℂ (1 - Φ ε).det :=
    (RingHom.map_det (algebraMap ℝ ℂ) (1 - Φ ε)).symm
  rw [isCharacteristicMultiplier_iff_det_smul_one_sub_eq_zero, one_smul,
    show (1 : Matrix (Fin n) (Fin n) ℂ) - (Φ ε).map (algebraMap ℝ ℂ) =
      (1 - Φ ε).map (algebraMap ℝ ℂ) by ext i j; by_cases h : i = j <;> simp [h],
    hdet1, h1det, map_zero]

private lemma norm_map_ofReal_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    ‖A.map (algebraMap ℝ ℂ) - B.map (algebraMap ℝ ℂ)‖ = ‖A - B‖ := by
  rw [show A.map (algebraMap ℝ ℂ) - B.map (algebraMap ℝ ℂ) = (A - B).map (algebraMap ℝ ℂ) by
    ext i j; simp, Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  congr 1; exact congr_arg (Finset.sup Finset.univ) (funext fun i ↦ Finset.sum_congr rfl
    fun j _ ↦ by rw [Matrix.map_apply, Complex.coe_algebraMap]; exact Complex.nnNorm_real _)

private lemma norm_exp_ofReal_mul_sub_one_sub_le {ε T R D : ℝ} (hT : 0 < T) (hR : 0 ≤ R)
    (hε : |ε| ≤ R) {z : ℂ} (hzD : ‖z‖ ≤ D) : ‖Complex.exp (Complex.ofReal (ε * T) * z) -
      (1 + Complex.ofReal (ε * T) * z)‖ ≤ (T ^ 2 * D ^ 2 * Real.exp (R * T * D)) * ε ^ 2 := by
  have hz : ‖Complex.ofReal (ε * T) * z‖ ≤ R * T * D := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hT]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hε hT.le) hzD (norm_nonneg _) (mul_nonneg hR hT.le)
  have hle := norm_exp_sub_one_sub_le hz; rw [← Complex.exp_eq_exp_ℂ, sub_sub] at hle
  refine hle.trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hT, mul_pow, mul_pow,
    sq_abs]
  have hD2 : ‖z‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzD 2
  calc ε ^ 2 * T ^ 2 * ‖z‖ ^ 2 * Real.exp (R * T * D)
      ≤ ε ^ 2 * T ^ 2 * D ^ 2 * Real.exp (R * T * D) := by gcongr
    _ = (T ^ 2 * D ^ 2 * Real.exp (R * T * D)) * ε ^ 2 := by ring

private lemma norm_sub_exp_of_sub_lin_le {μ z : ℂ} {ε T R D A C : ℝ} (hT : 0 < T)
    (hR : 0 ≤ R) (hε : |ε| ≤ R) (hzD : ‖z‖ ≤ D)
    (hlin : ‖μ - (1 + Complex.ofReal (ε * T) * z)‖ ≤ A * ε ^ 2)
    (hC : A + T ^ 2 * D ^ 2 * Real.exp (R * T * D) ≤ C) :
    ‖μ - Complex.exp (Complex.ofReal (ε * T) * z)‖ ≤ C * ε ^ 2 := by
  rw [show μ - Complex.exp (Complex.ofReal (ε * T) * z) =
    (μ - (1 + Complex.ofReal (ε * T) * z)) -
      (Complex.exp (Complex.ofReal (ε * T) * z) - (1 + Complex.ofReal (ε * T) * z)) by ring]
  exact (norm_sub_le _ _).trans ((add_le_add hlin
    (norm_exp_ofReal_mul_sub_one_sub_le hT hR hε hzD)).trans
    (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hC (sq_nonneg _)))

/-- **Simple-eigenvalue `O(ε²)` multiplier expansion**: if `lam₀ : ℂ` is a simple root of
`J_ℂ.charpoly`, there is a characteristic-multiplier branch `μ : ℝ → ℂ` with `μ 0 = 1`
approximating both `Complex.exp (↑(ε * T) * lam₀)` and `1 + ↑(ε * T) * lam₀` to `O(ε²)`. -/
theorem exists_isCharacteristicMultiplier_simple_root {n : ℕ} {T ε₂ M : ℝ}
    (hT : 0 < T) (hε₂ : 0 < ε₂) (J : Matrix (Fin n) (Fin n) ℝ) {Φ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hΦ : ∀ ε ∈ Ioo (-ε₂) ε₂, ‖Φ ε - 1 - (ε * T) • J‖ ≤ M * ε ^ 2)
    {lam₀ : ℂ} (hsimple : (J.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity lam₀ = 1) :
    ∃ ε_star ∈ Ioo 0 ε₂, ∃ C₀ > 0, ∃ μ : ℝ → ℂ, μ 0 = 1 ∧
      (∀ ε ∈ Ioo (-ε_star) ε_star, ε ≠ 0 → IsCharacteristicMultiplier (Φ ε) (μ ε)) ∧
      (∀ ε ∈ Ioo (-ε_star) ε_star,
        ‖μ ε - Complex.exp (Complex.ofReal (ε * T) * lam₀)‖ ≤ C₀ * ε ^ 2 ∧
          ‖μ ε - (1 + Complex.ofReal (ε * T) * lam₀)‖ ≤ C₀ * ε ^ 2) := by
  let J_C : Matrix (Fin n) (Fin n) ℂ := J.map (algebraMap ℝ ℂ)
  have hsimple' : J_C.charpoly.rootMultiplicity lam₀ = 1 := hsimple
  have hroot : J_C.charpoly.IsRoot lam₀ := (Polynomial.rootMultiplicity_pos
    (Matrix.charpoly_monic J_C).ne_zero).mp (by rw [hsimple']; exact Nat.zero_lt_one)
  have hderiv_ne : J_C.charpoly.derivative.eval lam₀ ≠ 0 := fun hzero ↦
    (by rw [hsimple']; norm_num : ¬ (1 < J_C.charpoly.rootMultiplicity lam₀))
      ((Polynomial.one_lt_rootMultiplicity_iff_isRoot (Matrix.charpoly_monic J_C).ne_zero).mpr
        ⟨hroot, hzero⟩)
  let P : Matrix (Fin n) (Fin n) ℂ × ℂ → ℂ := fun p ↦
    (p.2 • (1 : Matrix (Fin n) (Fin n) ℂ) - p.1).det
  have hP_eval (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) : P (A, z) = A.charpoly.eval z := by
    simp only [P, Matrix.eval_charpoly]; congr 1; ext i j
    by_cases h : i = j <;> simp [Matrix.scalar_apply, h]
  have hP_smooth : ContDiff ℂ 2 P := by
    have hdet (p : Matrix (Fin n) (Fin n) ℂ × ℂ) : P p = ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n,
          (p.2 • (1 : Matrix (Fin n) (Fin n) ℂ) - p.1) (σ i) i := by
      dsimp only [P]; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_; simp [Units.smul_def, zsmul_eq_mul]
    simp_rw [funext hdet]
    refine ContDiff.sum fun σ _ ↦ ContDiff.mul contDiff_const (contDiff_prod fun i _ ↦ ?_)
    let L : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ := LinearMap.mkContinuous
      { toFun := fun A ↦ A (σ i) i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 fun A ↦ by change ‖A (σ i) i‖ ≤ 1 * ‖A‖; rw [one_mul]; exact
        Matrix.norm_apply_le_linfty_opNorm A (σ i) i
    have hentry : ContDiff ℂ 2 (fun p : Matrix (Fin n) (Fin n) ℂ × ℂ ↦ p.1 (σ i) i) :=
      L.contDiff.comp contDiff_fst
    by_cases h : σ i = i
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, h]
      exact contDiff_snd.sub (by simpa only [h] using hentry)
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero, zero_sub]
      exact hentry.neg
  have hP_at : ContDiffAt ℂ 2 P (J_C, lam₀) := hP_smooth.contDiffAt
  have h2ne : (2 : ℕ∞ω) ≠ 0 := by simp
  have hP_inv : (fderiv ℂ P (J_C, lam₀) ∘L
      ContinuousLinearMap.inr ℂ (Matrix (Fin n) (Fin n) ℂ) ℂ).IsInvertible := by
    have hslice : HasDerivAt (fun z : ℂ ↦ P (J_C, z)) (J_C.charpoly.derivative.eval lam₀) lam₀ := by
      simp_rw [hP_eval]; exact J_C.charpoly.hasDerivAt lam₀
    have hslice_fd : HasFDerivAt (fun z : ℂ ↦ P (J_C, z))
        (ContinuousLinearMap.toSpanSingleton ℂ (J_C.charpoly.derivative.eval lam₀)) lam₀ := by
      convert hslice.hasFDerivAt
    have heq := ((hP_at.differentiableAt h2ne).hasFDerivAt.comp lam₀
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) J_C lam₀)).unique hslice_fd
    let d := J_C.charpoly.derivative.eval lam₀
    let e : ℂ ≃L[ℂ] ℂ :=
      { toFun := fun z ↦ d * z, map_add' := fun _ _ ↦ by ring,
        map_smul' := fun _ _ ↦ by simp; ring, invFun := fun z ↦ d⁻¹ * z,
        left_inv := fun _ ↦ by simp [d, hderiv_ne], right_inv := fun _ ↦ by simp [d, hderiv_ne],
        continuous_toFun := continuous_const.mul continuous_id,
        continuous_invFun := continuous_const.mul continuous_id }
    refine ⟨e, (by ext; simp [e, d, mul_comm] :
      (e : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.toSpanSingleton ℂ d).trans heq.symm⟩
  let Λ : Matrix (Fin n) (Fin n) ℂ → ℂ := hP_at.implicitFunction h2ne hP_inv
  have hΛ_self : Λ J_C = lam₀ := hP_at.implicitFunction_apply_self h2ne hP_inv
  have hΛ_root : ∀ᶠ A in 𝓝 J_C, P (A, Λ A) = 0 := by
    filter_upwards [hP_at.eventually_apply_implicitFunction h2ne hP_inv] with A hA
    rw [hA, hP_eval, hroot.eq_zero]
  obtain ⟨L_Λ, N_lip, hN_lip, hΛ_lip⟩ :=
    ((hP_at.contDiffAt_implicitFunction h2ne hP_inv).of_le one_le_two).exists_lipschitzOnWith
  obtain ⟨r_A, hrA_pos, hrA_ball⟩ := Metric.mem_nhds_iff.mp (hΛ_root.and hN_lip)
  let B := rescaledMonodromyMatrix J Φ T
  let ε_star : ℝ := min (ε₂ / 2) (r_A * T / (2 * (|M| + 1)))
  have hεs_pos : 0 < ε_star := lt_min (half_pos hε₂) (div_pos (mul_pos hrA_pos hT) (by positivity))
  have hεs_lt : ε_star < ε₂ := (min_le_left _ _).trans_lt (half_lt_self hε₂)
  let μ : ℝ → ℂ := fun ε ↦ 1 + Complex.ofReal (ε * T) * Λ ((B ε).map (algebraMap ℝ ℂ))
  let C₀ : ℝ := (L_Λ : ℝ) * |M| + T ^ 2 * ‖lam₀‖ ^ 2 * Real.exp (ε_star * T * ‖lam₀‖) + 1
  have hB_dist : ∀ ε ∈ Ioo (-ε_star) ε_star,
      ‖(B ε).map (algebraMap ℝ ℂ) - J_C‖ < r_A := fun ε hε ↦ by
    rw [norm_map_ofReal_sub]
    calc ‖B ε - J‖ ≤ (M / T) * |ε| := rescaledMonodromyMatrix_norm_sub_le hT hΦ
          ⟨by linarith [hε.1, hεs_lt], by linarith [hε.2, hεs_lt]⟩
      _ ≤ ((|M| + 1) / T) * |ε| := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith [le_abs_self M]) hT.le) (abs_nonneg _)
      _ < ((|M| + 1) / T) * (r_A * T / (2 * (|M| + 1))) :=
          mul_lt_mul_of_pos_left ((abs_lt.mpr hε).trans_le (min_le_right _ _)) (by positivity)
      _ = r_A / 2 := by field_simp [hT.ne']
      _ < r_A := half_lt_self hrA_pos
  refine ⟨ε_star, ⟨hεs_pos, hεs_lt⟩, C₀, by positivity, μ, by simp [μ],
    fun ε hε hε0 ↦ ?_, fun ε hε ↦ ?_⟩
  · have hP0 := (hrA_ball (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hB_dist ε hε))).1
    rw [hP_eval] at hP0
    exact (isCharacteristicMultiplier_iff_rescaledMonodromyMatrix hT.ne' J Φ hε0 _).mpr hP0
  · have hB_mem := (hrA_ball (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hB_dist ε hε))).2
    have hΛ_bd : ‖Λ ((B ε).map (algebraMap ℝ ℂ)) - lam₀‖ ≤ (L_Λ : ℝ) * (|M| / T * |ε|) := by
      have h1 : ‖Λ ((B ε).map (algebraMap ℝ ℂ)) - lam₀‖ ≤
          ↑L_Λ * ‖(B ε).map (algebraMap ℝ ℂ) - J_C‖ := by
        simpa only [dist_eq_norm, show hP_at.implicitFunction h2ne hP_inv J_C = lam₀ from hΛ_self]
          using hΛ_lip.dist_le_mul ((B ε).map (algebraMap ℝ ℂ)) hB_mem J_C (mem_of_mem_nhds hN_lip)
      rw [norm_map_ofReal_sub] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left ((rescaledMonodromyMatrix_norm_sub_le hT hΦ
        ⟨by linarith [hε.1, hεs_lt], by linarith [hε.2, hεs_lt]⟩).trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (le_abs_self M) hT.le) (abs_nonneg _))) L_Λ.coe_nonneg)
    have hlin : ‖μ ε - (1 + Complex.ofReal (ε * T) * lam₀)‖ ≤ ((L_Λ : ℝ) * |M|) * ε ^ 2 := by
      rw [show μ ε - (1 + Complex.ofReal (ε * T) * lam₀) =
          Complex.ofReal (ε * T) * (Λ ((B ε).map (algebraMap ℝ ℂ)) - lam₀) by simp only [μ]; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hT]
      exact (mul_le_mul_of_nonneg_left hΛ_bd (by positivity)).trans_eq
        (by rw [← sq_abs ε, sq]; field_simp [hT.ne'])
    have hK0 : 0 ≤ T ^ 2 * ‖lam₀‖ ^ 2 * Real.exp (ε_star * T * ‖lam₀‖) := by positivity
    exact ⟨norm_sub_exp_of_sub_lin_le hT hεs_pos.le (abs_lt.mpr hε).le le_rfl hlin
      (by simp only [C₀]; linarith),
      hlin.trans (mul_le_mul_of_nonneg_right (by simp only [C₀]; linarith) (sq_nonneg _))⟩

/-- **Diagonalizable `O(ε²)` multiplier expansion** via the `ℓ_∞` Bauer–Fike theorem. -/
theorem exists_norm_sub_exp_le_of_diagonalizable {n : ℕ} {T ε₂ M : ℝ}
    (hT : 0 < T) (hε₂ : 0 < ε₂) (J : Matrix (Fin n) (Fin n) ℝ) {Φ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hΦ : ∀ ε ∈ Ioo (-ε₂) ε₂, ‖Φ ε - 1 - (ε * T) • J‖ ≤ M * ε ^ 2)
    {V : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℂ}
    (hV : IsUnit V) (hJ : J.map (algebraMap ℝ ℂ) = V * Matrix.diagonal d * V⁻¹) :
    ∃ C_diag > 0, ∀ ε ∈ Ioo (-ε₂) ε₂, ε ≠ 0 → ∀ μ : ℂ,
      IsCharacteristicMultiplier (Φ ε) μ →
      ∃ j : Fin n, ‖μ - Complex.exp (Complex.ofReal (ε * T) * d j)‖ ≤ C_diag * ε ^ 2 := by
  let C_diag : ℝ := V.linftyCondNumber * |M| + T ^ 2 * ‖d‖ ^ 2 * Real.exp (ε₂ * T * ‖d‖) + 1
  have hC_pos : 0 < C_diag := by
    have hV0 := Matrix.linftyCondNumber_nonneg V
    have hK0 : 0 ≤ T ^ 2 * ‖d‖ ^ 2 * Real.exp (ε₂ * T * ‖d‖) := by positivity
    linarith [mul_nonneg hV0 (abs_nonneg M)]
  refine ⟨C_diag, hC_pos, fun ε hε hε0 μ hμ ↦ ?_⟩
  let lam : ℂ := (μ - 1) / Complex.ofReal (ε * T)
  have hμ_eq : μ = 1 + Complex.ofReal (ε * T) * lam := by
    simp only [lam]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (mul_ne_zero hε0 hT.ne'))]; ring
  rw [hμ_eq, isCharacteristicMultiplier_iff_rescaledMonodromyMatrix hT.ne' J Φ hε0 lam,
    isCharacteristicMultiplier_iff_hasEigenvalue_toLin'] at hμ
  let B := rescaledMonodromyMatrix J Φ T
  let E_C := (B ε).map (algebraMap ℝ ℂ) - J.map (algebraMap ℝ ℂ)
  rw [show (B ε).map (algebraMap ℝ ℂ) = J.map (algebraMap ℝ ℂ) + E_C by simp [E_C] ] at hμ
  obtain ⟨j, hj⟩ := Matrix.exists_norm_sub_le_linftyCondNumber_mul_of_hasEigenvalue hV hJ hμ
  have hE_norm : ‖E_C‖ ≤ (|M| / T) * |ε| := by
    rw [show E_C = (B ε).map (algebraMap ℝ ℂ) - J.map (algebraMap ℝ ℂ) from rfl,
      norm_map_ofReal_sub]
    exact (rescaledMonodromyMatrix_norm_sub_le hT hΦ hε).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self M) hT.le) (abs_nonneg _))
  have hlin : ‖μ - (1 + Complex.ofReal (ε * T) * d j)‖ ≤ (V.linftyCondNumber * |M|) * ε ^ 2 := by
    rw [show μ - (1 + Complex.ofReal (ε * T) * d j) =
        Complex.ofReal (ε * T) * (lam - d j) by rw [hμ_eq]; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hT]
    exact (mul_le_mul_of_nonneg_left (hj.trans (mul_le_mul_of_nonneg_left hE_norm
      (Matrix.linftyCondNumber_nonneg V))) (by positivity)).trans_eq
      (by rw [← sq_abs ε, sq]; field_simp [hT.ne'])
  exact ⟨j, norm_sub_exp_of_sub_lin_le hT hε₂.le (abs_lt.mpr hε).le (norm_le_pi_norm d j) hlin
    (by simp only [C_diag]; linarith)⟩

/-- Operator-norm bound from an entrywise bound on `Matrix (Fin n) (Fin n) ℝ`. -/
theorem norm_sub_le_nat_mul_of_abs_le {n : ℕ} {T M : ℝ} {J : Matrix (Fin n) (Fin n) ℝ}
    {Φ : ℝ → Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hΦ : ∀ i j : Fin n, |(Φ ε - 1 - (ε * T) • J) i j| ≤ M * ε ^ 2) :
    ‖Φ ε - 1 - (ε * T) • J‖ ≤ ((n : ℝ) * max M 0) * ε ^ 2 :=
  (linfty_opNorm_le_nat_mul_of_abs_le (mul_nonneg (le_max_right M 0) (sq_nonneg ε))
    fun i j ↦ (hΦ i j).trans (mul_le_mul_of_nonneg_right (le_max_left M 0) (sq_nonneg _))).trans_eq
    (by ring)

end MultiplierAsymptotics

/-! ## Section 4: `2 × 2` Jordan-Block `Θ(ε^{3/2})` Sharpness -/

section JordanSharpness
open scoped Matrix.Norms.Operator

/-- The `2 × 2` Jordan-block base matrix `![![1, 1], ![0, 1]]`. -/
def jordanSharpnessBaseMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1] ]

/-- Defining equality for `PaperLib.Dynamics.jordanSharpnessBaseMatrix`. -/
theorem jordanSharpnessBaseMatrix_def :
    jordanSharpnessBaseMatrix = Matrix.of ![![1, 1], ![0, 1] ] := by
  rw [jordanSharpnessBaseMatrix]

/-- The `2 × 2` lower-triangular perturbation matrix `![![0, 0], ![1, 0]]`. -/
def jordanSharpnessPerturbMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0] ]

/-- Defining equality for `PaperLib.Dynamics.jordanSharpnessPerturbMatrix`. -/
theorem jordanSharpnessPerturbMatrix_def :
    jordanSharpnessPerturbMatrix = Matrix.of ![![0, 0], ![1, 0] ] := by
  rw [jordanSharpnessPerturbMatrix]

/-- Autonomous linear vector field `G(t, x) = J x` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def jordanSharpnessField (_t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := Matrix.toEuclideanCLM (𝕜 := ℝ) jordanSharpnessBaseMatrix x

/-- Defining equality for `PaperLib.Dynamics.jordanSharpnessField`. -/
theorem jordanSharpnessField_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    jordanSharpnessField t x = Matrix.toEuclideanCLM (𝕜 := ℝ) jordanSharpnessBaseMatrix x := by
  rw [jordanSharpnessField]

/-- Autonomous perturbation field `R(t, x, ε) = E₂₁ x` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def jordanSharpnessRemainder (_t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (_ε : ℝ) :
    EuclideanSpace ℝ (Fin 2) := Matrix.toEuclideanCLM (𝕜 := ℝ) jordanSharpnessPerturbMatrix x

/-- Defining equality for `PaperLib.Dynamics.jordanSharpnessRemainder`. -/
theorem jordanSharpnessRemainder_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    jordanSharpnessRemainder t x ε =
      Matrix.toEuclideanCLM (𝕜 := ℝ) jordanSharpnessPerturbMatrix x := by
  rw [jordanSharpnessRemainder]

/-- Determinant of `jordanSharpnessBaseMatrix` equals `1`. -/
theorem det_jordanSharpnessBaseMatrix : jordanSharpnessBaseMatrix.det = 1 := by
  rw [jordanSharpnessBaseMatrix, Matrix.det_fin_two]; norm_num

/-- Period-averaged vector field of `jordanSharpnessField` over `T = 1` equals `J x`. -/
theorem averagedVectorField_jordanSharpnessField :
    averagedVectorField 1 jordanSharpnessField =
      fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) jordanSharpnessBaseMatrix x := by
  ext x i
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp i) (averagedVectorField_autonomous
    one_ne_zero (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) jordanSharpnessBaseMatrix y) x)

/-- Along `x(t, ε) = 0`, the monodromy matrix equals `NormedSpace.exp (ε • J + ε ^ 2 • E₂₁)`. -/
theorem averagedMonodromyMatrix_jordanSharpness_eq_exp (ε : ℝ) :
    averagedMonodromyMatrix jordanSharpnessField jordanSharpnessRemainder (fun _ _ ↦ 0) 1 ε =
      NormedSpace.exp (ε • jordanSharpnessBaseMatrix + ε ^ 2 • jordanSharpnessPerturbMatrix) := by
  have hgen : averagedVariationalGeneratorMatrix jordanSharpnessField jordanSharpnessRemainder
      (fun _ _ ↦ 0) ε = fun _ ↦
        ε • jordanSharpnessBaseMatrix + ε ^ 2 • jordanSharpnessPerturbMatrix := funext fun _ ↦ by
    rw [averagedVariationalGeneratorMatrix_def, averagedVariationalGenerator_def]
    change (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).symm
      (ε • fderiv ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) jordanSharpnessBaseMatrix) 0 +
        ε ^ 2 • fderiv ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) jordanSharpnessPerturbMatrix) 0) = _
    rw [ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv, map_add, map_smul, map_smul,
      StarAlgEquiv.symm_apply_apply, StarAlgEquiv.symm_apply_apply]
  have hgen_op : averagedVariationalGenerator jordanSharpnessField jordanSharpnessRemainder
      (fun _ _ ↦ 0) ε = fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
        (ε • jordanSharpnessBaseMatrix + ε ^ 2 • jordanSharpnessPerturbMatrix) := funext fun t ↦ by
    rw [← toEuclideanCLM_averagedVariationalGeneratorMatrix jordanSharpnessField
      jordanSharpnessRemainder (fun _ _ ↦ 0) ε t, hgen]
  have hcont : Continuous (averagedVariationalGenerator jordanSharpnessField
      jordanSharpnessRemainder (fun _ _ ↦ 0) ε) := by rw [hgen_op]; exact continuous_const
  refine (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).injective ?_
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (averagedMonodromyMatrix jordanSharpnessField
      jordanSharpnessRemainder (fun _ _ ↦ 0) 1 ε) = Matrix.toEuclideanCLM (𝕜 := ℝ)
      (NormedSpace.exp (ε • jordanSharpnessBaseMatrix + ε ^ 2 • jordanSharpnessPerturbMatrix))
  rw [toEuclideanCLM_averagedMonodromyMatrix hcont, toEuclideanCLM_exp,
    averagedMonodromyOp_def, averagedVariationalOp_def, hgen_op, TauCeti.dysonSeriesLeft_const,
    one_smul]

/-- Explicit hyperbolic matrix formula for `NormedSpace.exp (ε • J + ε ^ 2 • E₂₁)` when `ε > 0`. -/
theorem exp_jordanSharpness_eq_cosh_sinh {ε : ℝ} (hε : 0 < ε) :
    NormedSpace.exp (ε • jordanSharpnessBaseMatrix + ε ^ 2 • jordanSharpnessPerturbMatrix) =
      Real.exp ε • Matrix.of
        ![![Real.cosh (ε ^ (3 / 2 : ℝ)), ε ^ (-1 / 2 : ℝ) * Real.sinh (ε ^ (3 / 2 : ℝ))],
          ![ε ^ (1 / 2 : ℝ) * Real.sinh (ε ^ (3 / 2 : ℝ)), Real.cosh (ε ^ (3 / 2 : ℝ))] ] := by
  let A := ε • jordanSharpnessBaseMatrix + ε ^ 2 • jordanSharpnessPerturbMatrix
  let s := Real.sqrt ε; have hs_pos : 0 < s := Real.sqrt_pos.mpr hε
  have hs_sq : s ^ 2 = ε := Real.sq_sqrt hε.le
  have hs1 : s = ε ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow ε
  have hs_inv : s⁻¹ = ε ^ (-1 / 2 : ℝ) := by rw [hs1, ← Real.rpow_neg hε.le]; norm_num
  have hs3 : s ^ 3 = ε ^ (3 / 2 : ℝ) := by
    rw [hs1, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]; norm_num
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, s⁻¹], ![s, 0] ]
  have hB2 : B * B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two, hs_pos.ne']
  have hA_eq : A = ε • (1 : Matrix (Fin 2) (Fin 2) ℝ) + s ^ 3 • B := by
    have h1 : s ^ 3 * s⁻¹ = ε := by rw [show s ^ 3 * s⁻¹ = s ^ 2 by field_simp [hs_pos.ne'], hs_sq]
    have h2 : s ^ 3 * s = ε ^ 2 := by rw [show s ^ 3 * s = (s ^ 2) ^ 2 by ring, hs_sq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, jordanSharpnessBaseMatrix, jordanSharpnessPerturbMatrix, h1, h2]
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
    (Real.exp (t * ε) * Real.cosh (t * s ^ 3)) • 1 + (Real.exp (t * ε) * Real.sinh (t * s ^ 3)) • B
  have hM_deriv (t : ℝ) : HasDerivAt M (A * M t) t := by
    have he := (Real.hasDerivAt_exp (t * ε)).comp t ((hasDerivAt_id' t).mul_const ε)
    have hc := (Real.hasDerivAt_cosh (t * s ^ 3)).comp t ((hasDerivAt_id' t).mul_const (s ^ 3))
    have hsh := (Real.hasDerivAt_sinh (t * s ^ 3)).comp t ((hasDerivAt_id' t).mul_const (s ^ 3))
    simp only [one_mul] at he hc hsh
    refine (((he.mul hc).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)).add
      ((he.mul hsh).smul_const B)).congr_deriv ?_
    dsimp only [Function.comp_apply, M]; rw [hA_eq]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hB2]; module
  have huniq := TauCeti.eq_dysonSeriesLeft_mul continuous_const hM_deriv 1
  rw [show M 0 = 1 by simp [M], mul_one, TauCeti.dysonSeriesLeft_const, one_smul] at huniq
  refine huniq.symm.trans ?_
  ext i j; fin_cases i <;> fin_cases j
  · simp [M, B, hs3]
  · simpa [M, B] using (by rw [hs3, hs_inv]; ring : Real.exp ε * Real.sinh (s ^ 3) * s⁻¹ =
      Real.exp ε * (ε ^ (-1 / 2 : ℝ) * Real.sinh (ε ^ (3 / 2 : ℝ))))
  · simpa [M, B] using (by rw [hs3, hs1]; ring : Real.exp ε * Real.sinh (s ^ 3) * s =
      Real.exp ε * (ε ^ (1 / 2 : ℝ) * Real.sinh (ε ^ (3 / 2 : ℝ))))
  · simp [M, B, hs3]

/-- The Jordan-block witness satisfies the `O(ε²)` monodromy asymptotic expansion. -/
theorem exists_norm_averagedMonodromyMatrix_jordanSharpness_sub_exp_le_sq :
    ∃ ε₂ ∈ Ioo (0 : ℝ) 1, ∃ M > 0, ∀ ε ∈ Ioo (-ε₂) ε₂,
      ‖averagedMonodromyMatrix jordanSharpnessField jordanSharpnessRemainder
            (fun _ _ ↦ 0) 1 ε - 1 - ε • jordanSharpnessBaseMatrix‖ ≤ M * ε ^ 2 ∧
        ‖averagedMonodromyMatrix jordanSharpnessField jordanSharpnessRemainder
            (fun _ _ ↦ 0) 1 ε - NormedSpace.exp (ε • jordanSharpnessBaseMatrix)‖ ≤ M * ε ^ 2 := by
  have hG : ContDiffOn ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      jordanSharpnessField p.1 p.2) (univ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) jordanSharpnessBaseMatrix).contDiff.comp
      contDiff_snd).contDiffOn
  have hR : ContDiffOn ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ ↦
      jordanSharpnessRemainder p.1 p.2.1 p.2.2)
      ((univ : Set ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ Ioo (-1 : ℝ) 1) :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) jordanSharpnessPerturbMatrix).contDiff.comp
      (contDiff_fst.comp contDiff_snd)).contDiffOn
  obtain ⟨ε₂, hε₂, M, hM, hbd⟩ := exists_norm_averagedMonodromyMatrix_sub_exp_le_sq
    (T := 1) (ε₀ := 1) (ε₁ := 1) (C := 0) (a := (0 : EuclideanSpace ℝ (Fin 2)))
    (x := fun _ _ ↦ 0) one_pos one_pos le_rfl isOpen_univ (mem_univ 0) hG hR
    (fun _ _ ↦ continuous_const) (fun _ _ _ ↦ mem_univ _) (fun _ _ _ _ ↦ by simp)
  have hJ : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (fderiv ℝ (averagedVectorField 1 jordanSharpnessField) 0).toLinearMap =
      jordanSharpnessBaseMatrix := by
    rw [averagedVectorField_jordanSharpnessField]
    change (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).symm
      (fderiv ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) jordanSharpnessBaseMatrix) 0) = _
    rw [ContinuousLinearMap.fderiv, StarAlgEquiv.symm_apply_apply]
  exact ⟨ε₂, hε₂, M, hM, fun ε hε ↦ by simpa only [mul_one, hJ] using hbd ε hε⟩

/-- Exact characteristic multipliers of the Jordan-block monodromy matrix for `ε > 0`. -/
theorem isCharacteristicMultiplier_jordanSharpness_iff {ε : ℝ} (hε : 0 < ε) (μ : ℂ) :
    IsCharacteristicMultiplier
        (averagedMonodromyMatrix jordanSharpnessField jordanSharpnessRemainder
          (fun _ _ ↦ 0) 1 ε) μ ↔
      μ = Complex.ofReal (Real.exp (ε + ε ^ (3 / 2 : ℝ))) ∨
        μ = Complex.ofReal (Real.exp (ε - ε ^ (3 / 2 : ℝ))) := by
  rw [averagedMonodromyMatrix_jordanSharpness_eq_exp, exp_jordanSharpness_eq_cosh_sinh hε,
    isCharacteristicMultiplier_iff_det_smul_one_sub_eq_zero]
  let u := ε ^ (3 / 2 : ℝ); let s_pos := ε ^ (1 / 2 : ℝ); let s_neg := ε ^ (-1 / 2 : ℝ)
  have hs_prod : s_neg * s_pos = 1 := by
    rw [show s_neg * s_pos = ε ^ ((-1 / 2 : ℝ) + 1 / 2) from (Real.rpow_add hε _ _).symm]; norm_num
  let M : Matrix (Fin 2) (Fin 2) ℝ := Real.exp ε • Matrix.of
    ![![Real.cosh u, s_neg * Real.sinh u], ![s_pos * Real.sinh u, Real.cosh u] ]
  have hsum : Complex.ofReal (Real.exp (ε + u)) + Complex.ofReal (Real.exp (ε - u)) =
      2 * Complex.ofReal (Real.exp ε * Real.cosh u) := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
    congr 1; rw [Real.exp_add, Real.exp_sub, Real.cosh_eq, Real.exp_neg]; field_simp
  have hprod : Complex.ofReal (Real.exp (ε + u)) * Complex.ofReal (Real.exp (ε - u)) =
      Complex.ofReal (Real.exp ε ^ 2 * (Real.cosh u ^ 2 - Real.sinh u ^ 2)) := by
    rw [← Complex.ofReal_mul]; congr 1
    rw [Real.cosh_sq_sub_sinh_sq u, mul_one, sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have hdet_eq : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M.map (algebraMap ℝ ℂ)).det =
      (μ - Complex.ofReal (Real.exp (ε + u))) * (μ - Complex.ofReal (Real.exp (ε - u))) := by
    rw [Matrix.det_fin_two]
    simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.map_apply, Matrix.of_apply,
      smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
      zero_sub]
    change (μ - Complex.ofReal (Real.exp ε * Real.cosh u)) *
          (μ - Complex.ofReal (Real.exp ε * Real.cosh u)) -
        (-(Complex.ofReal (Real.exp ε * (s_neg * Real.sinh u)))) *
          (-(Complex.ofReal (Real.exp ε * (s_pos * Real.sinh u)))) = _
    have hss : (-(Complex.ofReal (Real.exp ε * (s_neg * Real.sinh u)))) *
        (-(Complex.ofReal (Real.exp ε * (s_pos * Real.sinh u)))) =
        Complex.ofReal (Real.exp ε) ^ 2 * Complex.ofReal (Real.sinh u) ^ 2 := by
      simp only [neg_mul_neg, ← Complex.ofReal_mul]
      rw [show Real.exp ε * (s_neg * Real.sinh u) * (Real.exp ε * (s_pos * Real.sinh u)) =
        Real.exp ε ^ 2 * (s_neg * s_pos * Real.sinh u ^ 2) by ring, hs_prod, one_mul]
      simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    rw [hss, show (μ - Complex.ofReal (Real.exp ε * Real.cosh u)) *
        (μ - Complex.ofReal (Real.exp ε * Real.cosh u)) -
          Complex.ofReal (Real.exp ε) ^ 2 * Complex.ofReal (Real.sinh u) ^ 2 =
        μ ^ 2 - (2 * Complex.ofReal (Real.exp ε * Real.cosh u)) * μ +
          Complex.ofReal (Real.exp ε ^ 2 * (Real.cosh u ^ 2 - Real.sinh u ^ 2)) by
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub]; ring,
      ← hsum, ← hprod]; ring
  change (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M.map (algebraMap ℝ ℂ)).det = 0 ↔ _
  rw [hdet_eq, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Two-sided `Θ(ε ^ (3 / 2 : ℝ))` bounds for both Jordan-block multiplier branches on
`ε ∈ Ioc 0 (1 / 4)`. -/
theorem abs_exp_jordanSharpness_sub_exp_bounds {ε : ℝ} (hε : ε ∈ Ioc 0 (1 / 4)) :
    ((1 / 2) * ε ^ (3 / 2 : ℝ) ≤ |Real.exp (ε + ε ^ (3 / 2 : ℝ)) - Real.exp ε| ∧
      |Real.exp (ε + ε ^ (3 / 2 : ℝ)) - Real.exp ε| ≤ 4 * ε ^ (3 / 2 : ℝ)) ∧
    ((1 / 2) * ε ^ (3 / 2 : ℝ) ≤ |Real.exp (ε - ε ^ (3 / 2 : ℝ)) - Real.exp ε| ∧
      |Real.exp (ε - ε ^ (3 / 2 : ℝ)) - Real.exp ε| ≤ 4 * ε ^ (3 / 2 : ℝ)) := by
  let u : ℝ := ε ^ (3 / 2 : ℝ); have hu_pos : 0 < u := Real.rpow_pos_of_pos hε.1 _
  have hsqrt_le : ε ^ (1 / 2 : ℝ) ≤ 1 / 2 := (Real.rpow_le_rpow hε.1.le
    (hε.2.trans_eq (by norm_num : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ))) (by norm_num)).trans_eq
      (by rw [← Real.rpow_mul (by norm_num)]; norm_num)
  have hu_le : u ≤ 1 / 8 := by
    rw [show u = (ε ^ (1 / 2 : ℝ)) ^ 3 by
      change ε ^ (3 / 2 : ℝ) = _; rw [← Real.rpow_natCast, ← Real.rpow_mul hε.1.le]; norm_num]
    exact (pow_le_pow_left₀ (Real.rpow_nonneg hε.1.le _) hsqrt_le 3).trans_eq (by norm_num)
  have hexp_inv {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
    simpa [inv_inv] using inv_anti₀ (sub_pos.mpr hx)
      (by rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-x)] : 1 - x ≤ (Real.exp x)⁻¹)
  have hexp_ε_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε.1
  have hexp_ε_le : Real.exp ε ≤ 4 / 3 := (hexp_inv (by linarith [hε.2])).trans
    ((inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) (by linarith [hε.2])).trans_eq (by norm_num))
  have hexp_u_le : Real.exp u ≤ 8 / 7 := (hexp_inv (by linarith)).trans
    ((inv_anti₀ (by norm_num : (0 : ℝ) < 7 / 8) (by linarith)).trans_eq (by norm_num))
  have h1_sub_le : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
  have h1_sub_ge : (1 / 2 : ℝ) * u ≤ 1 - Real.exp (-u) := by
    have hinv : Real.exp (-u) ≤ (1 + u)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp u])
    have hfrac : (1 + u)⁻¹ ≤ 1 - (1 / 2) * u := by
      rw [← one_div, div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have h1_sub_nonneg : 0 ≤ 1 - Real.exp (-u) := by linarith [hu_pos, h1_sub_ge]
  have hexp_u_ge : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  have hexp_u_le' : Real.exp u - 1 ≤ (8 / 7) * u := by
    rw [show Real.exp u - 1 = Real.exp u * (1 - Real.exp (-u)) by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero] ]
    exact mul_le_mul hexp_u_le h1_sub_le h1_sub_nonneg (by positivity)
  have hplus : 0 ≤ Real.exp (ε + u) - Real.exp ε := by rw [Real.exp_add]; nlinarith
  have hminus_eq : Real.exp ε - Real.exp (ε - u) = Real.exp ε * (1 - Real.exp (-u)) := by
    rw [Real.exp_sub, Real.exp_neg, mul_sub, mul_one, div_eq_mul_inv]
  have hminus : 0 ≤ Real.exp ε - Real.exp (ε - u) := by
    rw [hminus_eq]; exact mul_nonneg (Real.exp_pos _).le h1_sub_nonneg
  change ((1 / 2) * u ≤ _ ∧ _ ≤ 4 * u) ∧ ((1 / 2) * u ≤ _ ∧ _ ≤ 4 * u)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [abs_of_nonneg hplus, Real.exp_add,
      show Real.exp ε * Real.exp u - Real.exp ε = Real.exp ε * (Real.exp u - 1) by ring]
    exact le_trans (by linarith) (mul_le_mul hexp_ε_gt.le hexp_u_ge hu_pos.le (by positivity))
  · rw [abs_of_nonneg hplus, Real.exp_add,
      show Real.exp ε * Real.exp u - Real.exp ε = Real.exp ε * (Real.exp u - 1) by ring]
    exact (mul_le_mul hexp_ε_le hexp_u_le' (by linarith [hu_pos, hexp_u_ge]) (by norm_num)).trans
      (by linarith [hu_pos])
  · rw [abs_sub_comm, abs_of_nonneg hminus, hminus_eq]
    exact le_trans (by linarith) (mul_le_mul_of_nonneg_right hexp_ε_gt.le h1_sub_nonneg)
  · rw [abs_sub_comm, abs_of_nonneg hminus, hminus_eq]
    exact (mul_le_mul hexp_ε_le h1_sub_le h1_sub_nonneg (by norm_num)).trans (by linarith [hu_pos])

/-- **Failure of `O(ε²)` multiplier approximation** for both Jordan-block branches. -/
theorem not_isBigO_sq_jordanSharpness :
    (¬ ∃ C > 0, ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
        |Real.exp (ε + ε ^ (3 / 2 : ℝ)) - Real.exp ε| ≤ C * ε ^ 2) ∧
      (¬ ∃ C > 0, ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
        |Real.exp (ε - ε ^ (3 / 2 : ℝ)) - Real.exp ε| ≤ C * ε ^ 2) := by
  have helper (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) : ¬ ∃ C > 0, ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      |Real.exp (ε + sgn * ε ^ (3 / 2 : ℝ)) - Real.exp ε| ≤ C * ε ^ 2 := by
    rintro ⟨C, hC, δ, hδ, hbd⟩
    let ε := min (δ / 2) (min (1 / 4) (1 / (4 * C + 1) ^ 2))
    have hε_pos : 0 < ε := lt_min (half_pos hδ) (lt_min (by norm_num) (by positivity))
    have hlb : (1 / 2) * ε ^ (3 / 2 : ℝ) ≤
        |Real.exp (ε + sgn * ε ^ (3 / 2 : ℝ)) - Real.exp ε| := by
      have hIoc : ε ∈ Ioc 0 (1 / 4) := ⟨hε_pos, (min_le_right _ _).trans (min_le_left _ _)⟩
      rcases hsgn with rfl | rfl
      · simpa using (abs_exp_jordanSharpness_sub_exp_bounds hIoc).1.1
      · simpa [sub_eq_add_neg] using (abs_exp_jordanSharpness_sub_exp_bounds hIoc).2.1
    have hcomb := hlb.trans (hbd ε ⟨hε_pos, (min_le_left _ _).trans_lt (half_lt_self hδ)⟩)
    rw [show ε ^ 2 = ε ^ (3 / 2 : ℝ) * ε ^ (1 / 2 : ℝ) by
      rw [← Real.rpow_add hε_pos, ← Real.rpow_natCast ε 2]; norm_num, ← mul_assoc] at hcomb
    have hrpow_pos : 0 < ε ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hε_pos _
    have hcancel : 1 / 2 ≤ C * ε ^ (1 / 2 : ℝ) := by nlinarith
    have hhalf_le : ε ^ (1 / 2 : ℝ) ≤ 1 / (4 * C + 1) :=
      (Real.rpow_le_rpow hε_pos.le ((min_le_right _ _).trans (min_le_right _ _))
        (by norm_num)).trans_eq (by
        rw [one_div, ← Real.rpow_natCast (4 * C + 1) 2, ← Real.rpow_neg (by linarith),
          ← Real.rpow_mul (by linarith)]; norm_num; rw [Real.rpow_neg_one])
    have hlt : C * ε ^ (1 / 2 : ℝ) < 1 / 2 := (mul_le_mul_of_nonneg_left hhalf_le hC.le).trans_lt
      (by rw [mul_one_div, div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith)
    linarith
  exact ⟨by simpa using helper 1 (Or.inl rfl),
    by simpa [sub_eq_add_neg] using helper (-1) (Or.inr rfl)⟩

end JordanSharpness
end PaperLib.Dynamics
