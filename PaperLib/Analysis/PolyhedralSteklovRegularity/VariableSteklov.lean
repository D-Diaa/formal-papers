/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen
public import PaperLib.Analysis.PolyhedralSteklovRegularity.TraceCompactness
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Examples.Disc
public import TauCeti.MeasureTheory.Function.Lp.BilinearMap
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Order.Northcott.Enumeration

/-!
# Variable-Coefficient Steklov Variational Problem, Discrete Spectrum, and Weighted Green's Identity

Variable-coefficient Steklov boundary eigenvalue and Robin source variational theory for
`-\mathrm{div}(\alpha \nabla u) + \beta u = 0` in `\Omega`, `\alpha \partial_\nu u = \lambda u` on
`\partial\Omega`, directly on `TauCeti.W1p volume Ω 2` and `TauCeti.W1p.frontierTrace`.

## Main declarations

* `TauCeti.IsEllipticSteklovCoeff`, `TauCeti.IsLipschitzReactionCoeff`: elliptic diffusion-reaction
  and Lipschitz reaction coefficient predicates on open sets `\Omega`.
* `TauCeti.varSteklovFormL`, `TauCeti.isCoercive_varSteklovFormL`: basis-free continuous symmetric
  bilinear form `a_{\alpha,\beta}` via `TauCeti.lpBilinearForm` and its `\min(\alpha_0, \beta_0)`
  coercivity on `H^1(\Omega)`.
* `TauCeti.varSteklovSourceSol`, `TauCeti.existsUnique_varSteklovSourceSol`,
  `TauCeti.norm_varSteklovSourceSol_le`: weak Robin/Steklov boundary source operator, unique
  solvability, and a priori `H^1(\Omega)` stability.
* `TauCeti.IsVarSteklovEigenfunction`, `TauCeti.IsVarSteklovEigenvalue`,
  `TauCeti.IsNormalizedVarSteklovEigenpair`: variable-coefficient Steklov eigenfunctions,
  eigenvalues, normalized eigenpairs, positivity, Rayleigh quotient, and orthogonality.
* `TauCeti.varSteklov_constrained_rayleigh_le`,
  `TauCeti.exists_hilbertBasis_nat_isVarSteklovEigenvalue`: constrained Rayleigh lower bound and
  complete orthonormal boundary eigenbasis with `0 < \lambda_0 \le \lambda_1 \le \cdots \to \infty`.
* `TauCeti.setIntegral_openPolyhedron_weighted_green_first`: facet-by-facet weighted Green's first
  identity on bounded open convex polyhedra.
* `TauCeti.isEllipticSteklovCoeff_unitDisc_affine`,
  `TauCeti.isLipschitzReactionCoeff_unitDisc_affine`,
  `TauCeti.not_isEllipticSteklovCoeff_zero`, `TauCeti.not_isLipschitzReactionCoeff_unitDisc_step`,
  `TauCeti.exists_pos_isVarSteklovEigenvalue_unitDisc_affine`,
  `TauCeti.not_isVarSteklovEigenvalue_nonpos_unitDisc_affine`,
  `TauCeti.exists_isVarSteklovEigenfunction_and_not_unitDisc_affine`,
  `TauCeti.exists_isNormalizedVarSteklovEigenpair_and_not_unitDisc_affine`,
  `TauCeti.not_isCoercive_varSteklovFormL_zero`: concrete positive and negative witnesses.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti

/-! ### Elliptic variable-coefficient predicates -/

section VariableSteklovCoefficients

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- **Elliptic variable Steklov coefficients**: on an open set `\Omega \subseteq X`, `\alpha` is
`L_\alpha`-Lipschitz on `\Omega` with essential bounds `0 < \alpha_0 \le \alpha(x) \le M_\alpha`,
and `\beta` is measurable with essential bounds `0 < \beta_0 \le \beta(x) \le M_\beta`. -/
def IsEllipticSteklovCoeff (Ω : Opens X) (α β : X → ℝ) (α₀ Mα Lα β₀ Mβ : ℝ) : Prop :=
  0 < α₀ ∧ α₀ ≤ Mα ∧ 0 ≤ Lα ∧ 0 < β₀ ∧ β₀ ≤ Mβ ∧
    AEStronglyMeasurable α (volume.restrict (Ω : Set X)) ∧
    AEStronglyMeasurable β (volume.restrict (Ω : Set X)) ∧
    (∀ᵐ x ∂volume.restrict (Ω : Set X), α₀ ≤ α x ∧ α x ≤ Mα) ∧
    (∀ᵐ x ∂volume.restrict (Ω : Set X), β₀ ≤ β x ∧ β x ≤ Mβ) ∧
    ∀ x ∈ (Ω : Set X), ∀ y ∈ (Ω : Set X), |α x - α y| ≤ Lα * ‖x - y‖

/-- Definitional unfolding of `IsEllipticSteklovCoeff`. -/
@[simp, grind =]
theorem isEllipticSteklovCoeff_iff (Ω : Opens X) (α β : X → ℝ) (α₀ Mα Lα β₀ Mβ : ℝ) :
    IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ ↔
      0 < α₀ ∧ α₀ ≤ Mα ∧ 0 ≤ Lα ∧ 0 < β₀ ∧ β₀ ≤ Mβ ∧
        AEStronglyMeasurable α (volume.restrict (Ω : Set X)) ∧
        AEStronglyMeasurable β (volume.restrict (Ω : Set X)) ∧
        (∀ᵐ x ∂volume.restrict (Ω : Set X), α₀ ≤ α x ∧ α x ≤ Mα) ∧
        (∀ᵐ x ∂volume.restrict (Ω : Set X), β₀ ≤ β x ∧ β x ≤ Mβ) ∧
        ∀ x ∈ (Ω : Set X), ∀ y ∈ (Ω : Set X), |α x - α y| ≤ Lα * ‖x - y‖ := Iff.rfl

/-- Essential boundedness `\alpha \in L^\infty(\Omega)` of an elliptic diffusion coefficient. -/
theorem IsEllipticSteklovCoeff.memLp_alpha_top {Ω : Opens X} {α β : X → ℝ}
    {α₀ Mα Lα β₀ Mβ : ℝ} (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ) :
    MemLp α ⊤ (volume.restrict (Ω : Set X)) :=
  memLp_top_of_bound hcoeff.2.2.2.2.2.1 Mα <| hcoeff.2.2.2.2.2.2.2.1.mono fun _ hx ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (hcoeff.1.trans_le hx.1)]; exact hx.2

/-- Essential boundedness `\beta \in L^\infty(\Omega)` of an elliptic reaction coefficient. -/
theorem IsEllipticSteklovCoeff.memLp_beta_top {Ω : Opens X} {α β : X → ℝ}
    {α₀ Mα Lα β₀ Mβ : ℝ} (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ) :
    MemLp β ⊤ (volume.restrict (Ω : Set X)) :=
  memLp_top_of_bound hcoeff.2.2.2.2.2.2.1 Mβ <| hcoeff.2.2.2.2.2.2.2.2.1.mono fun _ hx ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (hcoeff.2.2.2.1.trans_le hx.1)]; exact hx.2

/-- Positive constant coefficients `(\alpha \equiv c_\alpha, \beta \equiv c_\beta)` satisfy
`IsEllipticSteklovCoeff` on every open set `\Omega \subseteq X`. -/
theorem isEllipticSteklovCoeff_const (Ω : Opens X) {cα cβ : ℝ} (hcα : 0 < cα) (hcβ : 0 < cβ) :
    IsEllipticSteklovCoeff Ω (fun _ ↦ cα) (fun _ ↦ cβ) cα cα 0 cβ cβ :=
  ⟨hcα, le_rfl, le_rfl, hcβ, le_rfl, aestronglyMeasurable_const, aestronglyMeasurable_const,
    Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩,
    Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ _ _ _ ↦ by simp⟩

/-- Unit constant coefficients `(\alpha \equiv 1, \beta \equiv 1)` satisfy
`IsEllipticSteklovCoeff` on every open set `\Omega \subseteq X`. -/
theorem isEllipticSteklovCoeff_one (Ω : Opens X) :
    IsEllipticSteklovCoeff Ω (fun _ ↦ 1) (fun _ ↦ 1) 1 1 0 1 1 :=
  isEllipticSteklovCoeff_const Ω one_pos one_pos

end VariableSteklovCoefficients

section LipschitzReactionCoefficient

variable {X : Type*} [NormedAddCommGroup X]

/-- **Lipschitz reaction coefficient predicate**: `\beta : X \to \mathbb{R}` is `L_\beta`-Lipschitz
on `\Omega` with `L_\beta \ge 0`. -/
def IsLipschitzReactionCoeff (Ω : Opens X) (β : X → ℝ) (Lβ : ℝ) : Prop :=
  0 ≤ Lβ ∧ ∀ x ∈ (Ω : Set X), ∀ y ∈ (Ω : Set X), |β x - β y| ≤ Lβ * ‖x - y‖

/-- Definitional unfolding of `IsLipschitzReactionCoeff`. -/
@[simp, grind =]
theorem isLipschitzReactionCoeff_iff (Ω : Opens X) (β : X → ℝ) (Lβ : ℝ) :
    IsLipschitzReactionCoeff Ω β Lβ ↔
      0 ≤ Lβ ∧ ∀ x ∈ (Ω : Set X), ∀ y ∈ (Ω : Set X), |β x - β y| ≤ Lβ * ‖x - y‖ := Iff.rfl

/-- Every constant reaction coefficient satisfies `IsLipschitzReactionCoeff` with `L_\beta = 0`. -/
theorem isLipschitzReactionCoeff_const (Ω : Opens X) (c : ℝ) :
    IsLipschitzReactionCoeff Ω (fun _ ↦ c) 0 :=
  ⟨le_rfl, fun _ _ _ _ ↦ by simp⟩

end LipschitzReactionCoefficient

/-! ### Bundled variable-coefficient Steklov bilinear form -/

section LpScalarInnerHelpers

variable {X J : Type*} [MeasurableSpace X] [NormedAddCommGroup J] [InnerProductSpace ℝ J]

private lemma smul_innerSL_apply (r : ℝ) (u v : J) :
    (((ContinuousLinearMap.id ℝ ℝ).smulRight (innerSL ℝ (E := J))) r) u v = r * ⟪u, v⟫_ℝ := by
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_apply,
    smul_eq_mul, innerSL_apply_apply]

private lemma lpBilinearForm_smul_inner_apply {μ : Measure X} {w : X → ℝ} (hw : MemLp w ⊤ μ)
    (U V : Lp J 2 μ) :
    lpBilinearMap μ
      ((((ContinuousLinearMap.id ℝ ℝ).smulRight (innerSL ℝ (E := J))).comp_memLp' hw).toLp _) U V =
      ∫ x, w x * ⟪U x, V x⟫_ℝ ∂μ := by
  rw [lpBilinearMap_apply]
  refine integral_congr_ae <| ((((ContinuousLinearMap.id ℝ ℝ).smulRight
    (innerSL ℝ (E := J))).comp_memLp' hw).coeFn_toLp).mono fun _ hx ↦ ?_
  dsimp only; rw [hx, Function.comp_apply, smul_innerSL_apply]

private lemma integrable_mul_inner_of_memLp {μ : Measure X} {w : X → ℝ} (hw : MemLp w ⊤ μ)
    (U V : Lp J 2 μ) : Integrable (fun x ↦ w x * ⟪U x, V x⟫_ℝ) μ :=
  memLp_one_iff_integrable.1 <|
    (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hw
      (memLp_one_iff_integrable.2 (L2.integrable_inner U V))

private lemma const_mul_norm_sq_le_integral_mul_inner {μ : Measure X} {w : X → ℝ}
    (hw : MemLp w ⊤ μ) {c₀ : ℝ} (hlow : ∀ᵐ x ∂μ, c₀ ≤ w x) (U : Lp J 2 μ) :
    c₀ * ‖U‖ ^ 2 ≤ ∫ x, w x * ⟪U x, U x⟫_ℝ ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
  refine integral_mono_ae ((L2.integrable_inner U U).const_mul c₀)
    (integrable_mul_inner_of_memLp hw U U) (hlow.mono fun _ hx ↦ ?_)
  dsimp only; exact mul_le_mul_of_nonneg_right hx real_inner_self_nonneg

private lemma abs_integral_mul_inner_le {μ : Measure X} {w : X → ℝ} (hw : MemLp w ⊤ μ)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ᵐ x ∂μ, |w x| ≤ M) (U V : Lp J 2 μ) :
    |∫ x, w x * ⟪U x, V x⟫_ℝ ∂μ| ≤ M * ‖U‖ * ‖V‖ := by
  let UN : Lp ℝ 2 μ := (Lp.memLp U).norm.toLp _
  let VN : Lp ℝ 2 μ := (Lp.memLp V).norm.toLp _
  have hnorm (W : Lp J 2 μ) : ‖(Lp.memLp W).norm.toLp _‖ = ‖W‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable W), ← Lp.norm_def]
  have hae_prod : (fun x ↦ ⟪UN x, VN x⟫_ℝ) =ᵐ[μ] fun x ↦ ‖U x‖ * ‖V x‖ := by
    filter_upwards [(Lp.memLp U).norm.coeFn_toLp, (Lp.memLp V).norm.coeFn_toLp] with x hUx hVx
    rw [RCLike.inner_apply, RCLike.conj_to_real, hUx, hVx, mul_comm]
  calc |∫ x, w x * ⟪U x, V x⟫_ℝ ∂μ|
      = ‖∫ x, w x * ⟪U x, V x⟫_ℝ ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖w x * ⟪U x, V x⟫_ℝ‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, M * (‖U x‖ * ‖V x‖) ∂μ := by
        refine integral_mono_ae (integrable_mul_inner_of_memLp hw U V).norm
          (((L2.integrable_inner (𝕜 := ℝ) UN VN).congr hae_prod).const_mul M) ?_
        filter_upwards [hbd] with x hx
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hx (abs_real_inner_le_norm (U x) (V x)) (abs_nonneg _) hM
    _ = M * ⟪UN, VN⟫_ℝ := by
        rw [integral_const_mul, L2.inner_def, integral_congr_ae hae_prod]
    _ ≤ M * (‖UN‖ * ‖VN‖) := mul_le_mul_of_nonneg_left (real_inner_le_norm UN VN) hM
    _ = M * ‖U‖ * ‖V‖ := by rw [hnorm U, hnorm V, mul_assoc]

end LpScalarInnerHelpers

section VariableSteklovForm

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- **Variable-coefficient Steklov energy bilinear form**
`a_{\alpha,\beta}(u, v) = \int_\Omega (\alpha \langle \nabla u, \nabla v \rangle + \beta u v)\,dx`
bundled as a continuous bilinear map on `H^1(\Omega)` via `TauCeti.lpBilinearForm`. -/
def varSteklovFormL (Ω : Opens X) {α β : X → ℝ}
    (hα : MemLp α ⊤ (volume.restrict (Ω : Set X)))
    (hβ : MemLp β ⊤ (volume.restrict (Ω : Set X))) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  (lpBilinearMap (volume.restrict (Ω : Set X))
    ((((ContinuousLinearMap.id ℝ ℝ).smulRight (innerSL ℝ (E := X))).comp_memLp' hα).toLp
      _)).bilinearComp (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
    (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)) +
  (lpBilinearMap (volume.restrict (Ω : Set X))
    ((((ContinuousLinearMap.id ℝ ℝ).smulRight (innerSL ℝ (E := ℝ))).comp_memLp' hβ).toLp
      _)).bilinearComp (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
    (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))

/-- Definitional formula for `varSteklovFormL` in terms of `TauCeti.lpBilinearForm`. -/
theorem varSteklovFormL_def (Ω : Opens X) {α β : X → ℝ}
    (hα : MemLp α ⊤ (volume.restrict (Ω : Set X)))
    (hβ : MemLp β ⊤ (volume.restrict (Ω : Set X))) :
    varSteklovFormL Ω hα hβ =
      (lpBilinearMap (volume.restrict (Ω : Set X))
        ((((ContinuousLinearMap.id ℝ ℝ).smulRight (innerSL ℝ (E := X))).comp_memLp' hα).toLp
          _)).bilinearComp (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
        (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)) +
      (lpBilinearMap (volume.restrict (Ω : Set X))
        ((((ContinuousLinearMap.id ℝ ℝ).smulRight (innerSL ℝ (E := ℝ))).comp_memLp' hβ).toLp
          _)).bilinearComp (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
        (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) := by rfl

private lemma varSteklovFormL_apply_split (Ω : Opens X) {α β : X → ℝ}
    (hα : MemLp α ⊤ (volume.restrict (Ω : Set X)))
    (hβ : MemLp β ⊤ (volume.restrict (Ω : Set X))) (u v : W1p volume Ω 2) :
    varSteklovFormL Ω hα hβ u v =
      (∫ x in (Ω : Set X), α x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ) +
        ∫ x in (Ω : Set X), β x * ⟪W1p.value u x, W1p.value v x⟫_ℝ := by
  rw [varSteklovFormL_def, add_apply, add_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.bilinearComp_apply,
    W1p.gradientL_apply, W1p.gradientL_apply, W1p.valueL_apply, W1p.valueL_apply,
    lpBilinearForm_smul_inner_apply hα, lpBilinearForm_smul_inner_apply hβ]

/-- Integral evaluation of `varSteklovFormL`:
`a_{\alpha,\beta}(u, v) =
\int_\Omega (\alpha \langle \nabla u, \nabla v \rangle + \beta u v)\,dx`. -/
@[simp, grind =]
theorem varSteklovFormL_apply (Ω : Opens X) {α β : X → ℝ}
    (hα : MemLp α ⊤ (volume.restrict (Ω : Set X)))
    (hβ : MemLp β ⊤ (volume.restrict (Ω : Set X))) (u v : W1p volume Ω 2) :
    varSteklovFormL Ω hα hβ u v =
      ∫ x in (Ω : Set X),
        (α x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ +
          β x * (W1p.value u x * W1p.value v x)) := by
  rw [varSteklovFormL_apply_split,
    ← integral_add (integrable_mul_inner_of_memLp hα _ _) (integrable_mul_inner_of_memLp hβ _ _)]
  exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by
    simp only [RCLike.inner_apply, RCLike.conj_to_real, mul_comm (W1p.value v _)]

/-- Symmetry of the variable-coefficient Steklov bilinear form on `H^1(\Omega)`. -/
theorem varSteklovFormL_symm (Ω : Opens X) {α β : X → ℝ}
    (hα : MemLp α ⊤ (volume.restrict (Ω : Set X)))
    (hβ : MemLp β ⊤ (volume.restrict (Ω : Set X))) (u v : W1p volume Ω 2) :
    varSteklovFormL Ω hα hβ u v = varSteklovFormL Ω hα hβ v u := by
  rw [varSteklovFormL_apply, varSteklovFormL_apply]
  exact integral_congr_ae <| Eventually.of_forall fun x ↦ by
    dsimp only; rw [real_inner_comm (W1p.gradient u x), mul_comm (W1p.value u x)]

/-- Almost-everywhere equal diffusion and reaction coefficients induce the same
`varSteklovFormL`. -/
theorem varSteklovFormL_congr_ae (Ω : Opens X) {α₁ α₂ β₁ β₂ : X → ℝ}
    (hα₁ : MemLp α₁ ⊤ (volume.restrict (Ω : Set X)))
    (hβ₁ : MemLp β₁ ⊤ (volume.restrict (Ω : Set X)))
    (hα₂ : MemLp α₂ ⊤ (volume.restrict (Ω : Set X)))
    (hβ₂ : MemLp β₂ ⊤ (volume.restrict (Ω : Set X)))
    (hα_eq : α₁ =ᵐ[volume.restrict (Ω : Set X)] α₂)
    (hβ_eq : β₁ =ᵐ[volume.restrict (Ω : Set X)] β₂) :
    varSteklovFormL Ω hα₁ hβ₁ = varSteklovFormL Ω hα₂ hβ₂ := by
  ext u v; rw [varSteklovFormL_apply, varSteklovFormL_apply]
  exact integral_congr_ae <| hα_eq.mp <| hβ_eq.mono fun _ hβx hαx ↦ by dsimp only; rw [hαx, hβx]

/-- At unit coefficients `\alpha \equiv 1, \beta \equiv 1`, the diagonal value of `varSteklovFormL`
equals the squared Hilbert `H^1(\Omega)` norm `\|u\|_{H^1(\Omega)}^2`. -/
theorem varSteklovFormL_one_apply_self (Ω : Opens X) (u : W1p volume Ω 2) :
    varSteklovFormL Ω (memLp_top_const (1 : ℝ)) (memLp_top_const (1 : ℝ)) u u = ‖u‖ ^ 2 := by
  rw [varSteklovFormL_apply_split, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, add_comm,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
  simp only [one_mul]

/-- Explicit upper bound `|a_{\alpha,\beta}(u, v)| \le \max(M_\alpha, M_\beta) \|u\| \|v\|` under
`IsEllipticSteklovCoeff`. -/
theorem abs_varSteklovFormL_le {Ω : Opens X} {α β : X → ℝ} {α₀ Mα Lα β₀ Mβ : ℝ}
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ) (u v : W1p volume Ω 2) :
    |varSteklovFormL Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top u v| ≤
      max Mα Mβ * ‖u‖ * ‖v‖ := by
  have hMα_nn : 0 ≤ Mα := hcoeff.1.le.trans hcoeff.2.1
  have h1 := abs_integral_mul_inner_le hcoeff.memLp_alpha_top hMα_nn
    (hcoeff.2.2.2.2.2.2.2.1.mono fun _ hx ↦
      (abs_of_pos (hcoeff.1.trans_le hx.1)).symm ▸ hx.2) (W1p.gradient u) (W1p.gradient v)
  have h2 := abs_integral_mul_inner_le hcoeff.memLp_beta_top
    (hcoeff.2.2.2.1.le.trans hcoeff.2.2.2.2.1)
    (hcoeff.2.2.2.2.2.2.2.2.1.mono fun _ hx ↦
      (abs_of_pos (hcoeff.2.2.2.1.trans_le hx.1)).symm ▸ hx.2) (W1p.value u) (W1p.value v)
  have hcs : ‖W1p.gradient u‖ * ‖W1p.gradient v‖ + ‖W1p.value u‖ * ‖W1p.value v‖ ≤ ‖u‖ * ‖v‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg u) (norm_nonneg v))
    rw [mul_pow, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u,
      W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq v]
    nlinarith [sq_nonneg (‖W1p.gradient u‖ * ‖W1p.value v‖ - ‖W1p.value u‖ * ‖W1p.gradient v‖)]
  rw [varSteklovFormL_apply_split]
  refine (abs_add_le _ _).trans ?_
  nlinarith [le_max_left Mα Mβ, le_max_right Mα Mβ, hMα_nn.trans (le_max_left Mα Mβ),
    mul_nonneg (norm_nonneg (W1p.gradient u)) (norm_nonneg (W1p.gradient v)),
    mul_nonneg (norm_nonneg (W1p.value u)) (norm_nonneg (W1p.value v))]

/-- Split lower bound `\alpha_0 \|\nabla u\|_{L^2(\Omega)}^2 + \beta_0 \|u\|_{L^2(\Omega)}^2 \le
a_{\alpha,\beta}(u, u)` under `IsEllipticSteklovCoeff`. -/
theorem varSteklovFormL_lower_split {Ω : Opens X} {α β : X → ℝ} {α₀ Mα Lα β₀ Mβ : ℝ}
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ) (u : W1p volume Ω 2) :
    α₀ * ‖W1p.gradient u‖ ^ 2 + β₀ * ‖W1p.value u‖ ^ 2 ≤
      varSteklovFormL Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top u u := by
  rw [varSteklovFormL_apply_split]
  exact add_le_add
    (const_mul_norm_sq_le_integral_mul_inner hcoeff.memLp_alpha_top
      (hcoeff.2.2.2.2.2.2.2.1.mono fun _ hx ↦ hx.1) (W1p.gradient u))
    (const_mul_norm_sq_le_integral_mul_inner hcoeff.memLp_beta_top
      (hcoeff.2.2.2.2.2.2.2.2.1.mono fun _ hx ↦ hx.1) (W1p.value u))

/-- Quantitative `H^1(\Omega)` coercivity lower bound
`\min(\alpha_0, \beta_0) \|u\|_{H^1(\Omega)}^2 \le a_{\alpha,\beta}(u, u)`. -/
theorem min_mul_norm_sq_le_varSteklovFormL {Ω : Opens X} {α β : X → ℝ} {α₀ Mα Lα β₀ Mβ : ℝ}
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ) (u : W1p volume Ω 2) :
    min α₀ β₀ * ‖u‖ ^ 2 ≤
      varSteklovFormL Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top u u := by
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u]
  linarith [varSteklovFormL_lower_split hcoeff u,
    mul_le_mul_of_nonneg_right (min_le_left α₀ β₀) (sq_nonneg ‖W1p.gradient u‖),
    mul_le_mul_of_nonneg_right (min_le_right α₀ β₀) (sq_nonneg ‖W1p.value u‖)]

/-- **Unconditional `H^1(\Omega)`-coercivity** of `varSteklovFormL` under `IsEllipticSteklovCoeff`
with coercivity constant `\min(\alpha_0, \beta_0) > 0`. -/
theorem isCoercive_varSteklovFormL {Ω : Opens X} {α β : X → ℝ} {α₀ Mα Lα β₀ Mβ : ℝ}
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ) :
    IsCoercive (varSteklovFormL Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top) :=
  ⟨min α₀ β₀, lt_min hcoeff.1 hcoeff.2.2.2.1, fun u ↦ by
    rw [mul_assoc, ← sq]; exact min_mul_norm_sq_le_varSteklovFormL hcoeff u⟩

end VariableSteklovForm

/-! ### Weak Robin/Steklov boundary source operator and eigenpairs -/

section VariableSteklovSource

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
  {α β : WithLp 2 (ℝ × E) → ℝ} {α₀ Mα Lα β₀ Mβ : ℝ}
  (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
  (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
  (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ)

/-- **Lax--Milgram weak Robin/Steklov boundary source solution operator**: sends
`f \in L^2(\partial\Omega, \mu_{\partial\Omega})` to the unique `u \in H^1(\Omega)` solving
`a_{\alpha,\beta}(u, v) = \langle f, \gamma_\Omega v \rangle_{L^2(\partial\Omega)}` for all
`v \in H^1(\Omega)`. -/
def varSteklovSourceSol :
    Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))) →L[ℝ] W1p volume Ω 2 :=
  (isCoercive_varSteklovFormL hcoeff).formSolutionMap
    (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb)

/-- Definitional formula for `varSteklovSourceSol` via `IsCoercive.formSolutionMap`. -/
theorem varSteklovSourceSol_def :
    varSteklovSourceSol hΩ hb hcoeff =
      (isCoercive_varSteklovFormL hcoeff).formSolutionMap
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb) := by rfl

/-- Variational boundary source identity satisfied by `varSteklovSourceSol`. -/
theorem varSteklovSourceSol_spec
    (f : Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E)))))) (v : W1p volume Ω 2) :
    varSteklovFormL Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top
      (varSteklovSourceSol hΩ hb hcoeff f) v =
      ⟪f, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v⟫_ℝ :=
  (isCoercive_varSteklovFormL hcoeff).apply_formSolutionMap
    (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb) f v

/-- Uniqueness characterization of `varSteklovSourceSol`: any `u \in H^1(\Omega)` solving the weak
boundary source equation equals `varSteklovSourceSol hΩ hb hcoeff f`. -/
theorem eq_varSteklovSourceSol
    {f : Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E)))))} {u : W1p volume Ω 2}
    (hu : ∀ v : W1p volume Ω 2,
      varSteklovFormL Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top u v =
        ⟪f, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v⟫_ℝ) :
    u = varSteklovSourceSol hΩ hb hcoeff f :=
  (isCoercive_varSteklovFormL hcoeff).eq_formSolutionMap
    (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb) hu

/-- Unique solvability of the weak variable-coefficient Robin/Steklov boundary source problem. -/
theorem existsUnique_varSteklovSourceSol
    (f : Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E)))))) :
    ∃! u : W1p volume Ω 2, ∀ v : W1p volume Ω 2,
      varSteklovFormL Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top u v =
        ⟪f, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v⟫_ℝ :=
  ⟨varSteklovSourceSol hΩ hb hcoeff f, varSteklovSourceSol_spec hΩ hb hcoeff f,
    fun _ hu ↦ eq_varSteklovSourceSol hΩ hb hcoeff hu⟩

/-- A priori `H^1(\Omega)` stability estimate
`\|\mathrm{varSteklovSourceSol}\,f\|_{H^1(\Omega)} \le (\|\gamma_\Omega\| / \min(\alpha_0,
\beta_0)) \|f\|_{L^2(\partial\Omega)}`. -/
theorem norm_varSteklovSourceSol_le
    (f : Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E)))))) :
    ‖varSteklovSourceSol hΩ hb hcoeff f‖ ≤
      (‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb‖ / min α₀ β₀) * ‖f‖ := by
  let u := varSteklovSourceSol hΩ hb hcoeff f
  have hγ₀ : 0 < min α₀ β₀ := lt_min hcoeff.1 hcoeff.2.2.2.1
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0]; exact mul_nonneg (div_nonneg (norm_nonneg _) hγ₀.le) (norm_nonneg f)
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    have hlow : min α₀ β₀ * ‖u‖ ^ 2 ≤
        ⟪f, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u⟫_ℝ :=
      varSteklovSourceSol_spec hΩ hb hcoeff f u ▸ min_mul_norm_sq_le_varSteklovFormL hcoeff u
    have hup : ⟪f, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u⟫_ℝ ≤
        ‖f‖ * (‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb‖ * ‖u‖) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb).le_opNorm u) (norm_nonneg f))
    have hle : min α₀ β₀ * ‖u‖ ≤
        ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb‖ * ‖f‖ :=
      le_of_mul_le_mul_right (by nlinarith) hu_pos
    rwa [div_mul_eq_mul_div, le_div_iff₀ hγ₀, mul_comm]

end VariableSteklovSource

section VariableSteklovEigenDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
  (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
  (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
  {α β : WithLp 2 (ℝ × E) → ℝ}
  (hα : MemLp α ⊤ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
  (hβ : MemLp β ⊤ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))

/-- **Variable-coefficient Steklov eigenfunction**: a nonzero `u \in H^1(\Omega)` solving
`a_{\alpha,\beta}(u, v) = \lambda \langle \gamma_\Omega u, \gamma_\Omega v \rangle` for all
`v \in H^1(\Omega)`. -/
def IsVarSteklovEigenfunction (lam : ℝ) (u : W1p volume Ω 2) : Prop :=
  u ≠ 0 ∧ ∀ v : W1p volume Ω 2,
    varSteklovFormL Ω hα hβ u v =
      lam * ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u,
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v⟫_ℝ

/-- Definitional unfolding of `IsVarSteklovEigenfunction`. -/
@[simp, grind =]
theorem isVarSteklovEigenfunction_iff (lam : ℝ) (u : W1p volume Ω 2) :
    IsVarSteklovEigenfunction hΩ hb hα hβ lam u ↔
      u ≠ 0 ∧ ∀ v : W1p volume Ω 2,
        varSteklovFormL Ω hα hβ u v =
          lam * ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u,
            W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v⟫_ℝ := Iff.rfl

/-- **Variable-coefficient Steklov eigenvalue**: a real number `\lambda` admitting a nonzero
variable-coefficient Steklov eigenfunction on `\Omega`. -/
def IsVarSteklovEigenvalue (lam : ℝ) : Prop :=
  ∃ u : W1p volume Ω 2, IsVarSteklovEigenfunction hΩ hb hα hβ lam u

/-- Definitional formula for `IsVarSteklovEigenvalue`. -/
theorem isVarSteklovEigenvalue_def (lam : ℝ) :
    IsVarSteklovEigenvalue hΩ hb hα hβ lam =
      ∃ u : W1p volume Ω 2, IsVarSteklovEigenfunction hΩ hb hα hβ lam u := by rfl

/-- Definitional unfolding of `IsVarSteklovEigenvalue`. -/
@[simp, grind =]
theorem isVarSteklovEigenvalue_iff (lam : ℝ) :
    IsVarSteklovEigenvalue hΩ hb hα hβ lam ↔
      ∃ u : W1p volume Ω 2, u ≠ 0 ∧ ∀ v : W1p volume Ω 2,
        varSteklovFormL Ω hα hβ u v =
          lam * ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u,
            W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v⟫_ℝ := Iff.rfl

/-- **Normalized variable-coefficient Steklov eigenpair**: a pair `(\lambda, u)` with
`\|\gamma_\Omega u\|_{L^2(\partial\Omega)} = 1` and
`a_{\alpha,\beta}(u, v) = \lambda \langle \gamma_\Omega u, \gamma_\Omega v \rangle` for all
`v \in H^1(\Omega)`. -/
def IsNormalizedVarSteklovEigenpair (lam : ℝ) (u : W1p volume Ω 2) : Prop :=
  ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u‖ = 1 ∧
    ∀ v : W1p volume Ω 2,
      varSteklovFormL Ω hα hβ u v =
        lam * ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u,
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v⟫_ℝ

/-- Definitional unfolding of `IsNormalizedVarSteklovEigenpair`. -/
@[simp, grind =]
theorem isNormalizedVarSteklovEigenpair_iff (lam : ℝ) (u : W1p volume Ω 2) :
    IsNormalizedVarSteklovEigenpair hΩ hb hα hβ lam u ↔
      ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u‖ = 1 ∧
        ∀ v : W1p volume Ω 2,
          varSteklovFormL Ω hα hβ u v =
            lam * ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u,
              W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v⟫_ℝ := Iff.rfl

end VariableSteklovEigenDefs

section VariableSteklovEigenpairLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
  {hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L}
  {hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))} {α β : WithLp 2 (ℝ × E) → ℝ}
  {hα : MemLp α ⊤ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))}
  {hβ : MemLp β ⊤ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))}
  {α₀ Mα Lα β₀ Mβ : ℝ} {lam lam₁ lam₂ : ℝ} {u u₁ u₂ : W1p volume Ω 2}

/-- Every variable-coefficient Steklov eigenfunction for elliptic coefficients has nonzero trace. -/
theorem IsVarSteklovEigenfunction.frontierTrace_ne_zero
    (hu : IsVarSteklovEigenfunction hΩ hb hα hβ lam u)
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ) :
    W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u ≠ 0 :=
  (isCoercive_varSteklovFormL hcoeff).apply_ne_zero_of_forall_apply_eq_smul_inner
    (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb) hu.1 hu.2

/-- Every variable-coefficient Steklov eigenvalue for elliptic coefficients is strictly positive. -/
theorem IsVarSteklovEigenfunction.pos_eigenvalue
    (hu : IsVarSteklovEigenfunction hΩ hb hα hβ lam u)
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ) : 0 < lam :=
  (isCoercive_varSteklovFormL hcoeff).pos_of_forall_apply_eq_smul_inner
    (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb) hu.1 hu.2

/-- Rayleigh quotient `\lambda = a_{\alpha,\beta}(u, u) / \|\gamma_\Omega u\|^2` for elliptic
variable-coefficient Steklov eigenfunctions. -/
theorem IsVarSteklovEigenfunction.rayleigh_eq
    (hu : IsVarSteklovEigenfunction hΩ hb hα hβ lam u)
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ) :
    lam = varSteklovFormL Ω hα hβ u u /
      ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u‖ ^ 2 := by
  have htr_pos := sq_pos_of_pos (norm_pos_iff.mpr (hu.frontierTrace_ne_zero hcoeff))
  have hself := hu.2 u; rw [real_inner_self_eq_norm_sq] at hself
  exact (eq_div_iff htr_pos.ne').2 hself.symm

/-- Boundary `L^2(\partial\Omega)` orthogonality of eigenfunctions at distinct eigenvalues. -/
theorem IsVarSteklovEigenfunction.inner_frontierTrace_eq_zero_of_ne
    (hu₁ : IsVarSteklovEigenfunction hΩ hb hα hβ lam₁ u₁)
    (hu₂ : IsVarSteklovEigenfunction hΩ hb hα hβ lam₂ u₂) (hne : lam₁ ≠ lam₂) :
    ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u₁,
      W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u₂⟫_ℝ = 0 := by
  have h1 := hu₁.2 u₂; have h2 := hu₂.2 u₁
  rw [varSteklovFormL_symm Ω hα hβ u₂ u₁, real_inner_comm] at h2
  exact (mul_eq_zero.mp (by linarith : (lam₁ - lam₂) *
    ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u₁,
      W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u₂⟫_ℝ = 0)).resolve_left
    (sub_ne_zero.mpr hne)

/-- Energy orthogonality `a_{\alpha,\beta}(u_1, u_2) = 0` at distinct eigenvalues. -/
theorem IsVarSteklovEigenfunction.form_eq_zero_of_ne
    (hu₁ : IsVarSteklovEigenfunction hΩ hb hα hβ lam₁ u₁)
    (hu₂ : IsVarSteklovEigenfunction hΩ hb hα hβ lam₂ u₂) (hne : lam₁ ≠ lam₂) :
    varSteklovFormL Ω hα hβ u₁ u₂ = 0 := by
  rw [hu₁.2 u₂, hu₁.inner_frontierTrace_eq_zero_of_ne hu₂ hne, mul_zero]

/-- Every normalized variable-coefficient Steklov eigenpair has nonzero boundary trace. -/
theorem IsNormalizedVarSteklovEigenpair.frontierTrace_ne_zero
    (h : IsNormalizedVarSteklovEigenpair hΩ hb hα hβ lam u) :
    W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u ≠ 0 := fun h0 ↦ by
  have h1 := h.1; rw [h0, norm_zero] at h1; exact zero_ne_one h1

/-- Every normalized variable-coefficient Steklov eigenpair has nonzero eigenfunction `u \ne 0`. -/
theorem IsNormalizedVarSteklovEigenpair.ne_zero
    (h : IsNormalizedVarSteklovEigenpair hΩ hb hα hβ lam u) : u ≠ 0 :=
  fun h0 ↦ h.frontierTrace_ne_zero (by rw [h0, map_zero])

/-- Every normalized variable-coefficient Steklov eigenpair yields a Steklov eigenfunction. -/
theorem IsNormalizedVarSteklovEigenpair.isVarSteklovEigenfunction
    (h : IsNormalizedVarSteklovEigenpair hΩ hb hα hβ lam u) :
    IsVarSteklovEigenfunction hΩ hb hα hβ lam u := ⟨h.ne_zero, h.2⟩

/-- Every normalized variable-coefficient Steklov eigenpair witnesses a Steklov eigenvalue. -/
theorem IsNormalizedVarSteklovEigenpair.isVarSteklovEigenvalue
    (h : IsNormalizedVarSteklovEigenpair hΩ hb hα hβ lam u) :
    IsVarSteklovEigenvalue hΩ hb hα hβ lam := ⟨u, h.isVarSteklovEigenfunction⟩

/-- Strict positivity `\lambda > 0` for normalized eigenpairs under elliptic coefficients. -/
theorem IsNormalizedVarSteklovEigenpair.pos_eigenvalue
    (h : IsNormalizedVarSteklovEigenpair hΩ hb hα hβ lam u)
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ) : 0 < lam :=
  h.isVarSteklovEigenfunction.pos_eigenvalue hcoeff

/-- Energy identity `\lambda = a_{\alpha,\beta}(u, u)` for a normalized Steklov eigenpair. -/
theorem IsNormalizedVarSteklovEigenpair.eq_form_self
    (h : IsNormalizedVarSteklovEigenpair hΩ hb hα hβ lam u) :
    lam = varSteklovFormL Ω hα hβ u u := by
  have hself := h.2 u; rw [real_inner_self_eq_norm_sq, h.1, one_pow, mul_one] at hself
  exact hself.symm

/-- Fixed-point source identity `u = \mathrm{varSteklovSourceSol}\,(\lambda \gamma_\Omega u)`. -/
theorem IsNormalizedVarSteklovEigenpair.eq_varSteklovSourceSol
    (h : IsNormalizedVarSteklovEigenpair hΩ hb hα hβ lam u)
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ) :
    u = varSteklovSourceSol hΩ hb hcoeff
      (lam • W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u) :=
  TauCeti.eq_varSteklovSourceSol hΩ hb hcoeff fun v ↦ by rw [real_inner_smul_left]; exact h.2 v

end VariableSteklovEigenpairLemmas

/-! ### Unconditional discrete Steklov spectral resolution and constrained Rayleigh bound -/

section VariableSteklovSpectrum

private lemma exists_nat_basis_variational_var
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hnot_fd : ¬ FiniteDimensional ℝ H) {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    {J : V →L[ℝ] H} (hJ_cpt : IsCompactOperator J) (hJ_dense : DenseRange J)
    (hsymm : ∀ u v : V, B u v = B v u) :
    ∃ (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (u : ℕ → V),
      (∀ k, 0 < lam k) ∧ Monotone lam ∧ Tendsto lam atTop atTop ∧
      (∀ k, u k ≠ 0) ∧ (∀ k, J (u k) = basis k) ∧
      (∀ (k : ℕ) (v : V), B (u k) v = lam k * ⟪basis k, J v⟫_ℝ) ∧
      ∀ s : ℝ, (∃ w : V, w ≠ 0 ∧ ∀ v : V, B w v = s * ⟪J w, J v⟫_ℝ) ↔ ∃ k, lam k = s := by
  obtain ⟨s, b, lam_s, u_s, hb_coe, hlam_pos, hu_ne, hJu, heq_B, hsum⟩ :=
    hB.exists_hilbertBasis_forall_apply_eq_smul_inner hJ_cpt hJ_dense hsymm
  have hS (g : s) : hB.formSolutionOperator J (b g) = (lam_s g)⁻¹ • b g := by
    classical
    refine (hsum (b g)).unique ?_
    convert hasSum_single (f := fun g' ↦ (lam_s g')⁻¹ • b.repr (b g) g' • b g') g
      (fun g' hg' ↦ by simp [b.repr_self, hg']) using 1
    simp [b.repr_self]
  have hfin (R : ℝ) : {g : s | lam_s g ≤ R}.Finite := by
    rcases le_or_gt R 0 with hR | hR
    · exact finite_empty.subset fun g hg ↦ absurd ((hlam_pos g).trans_le hg) hR.not_gt
    refine (b.orthonormal.finite_setOf_le_norm_apply
      (hB.isCompactOperator_formSolutionOperator hJ_cpt) (inv_pos.2 hR)).subset
      fun g (hg : lam_s g ≤ R) ↦ ?_
    rw [mem_ofPred_eq, hS, norm_smul, b.orthonormal.1 g, mul_one, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (hlam_pos g))]
    exact inv_anti₀ (hlam_pos g) hg
  have : Infinite s := by
    rw [← not_finite_iff_infinite]; intro hs; have := Fintype.ofFinite s
    exact hnot_fd (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  obtain ⟨e, he_mono⟩ := exists_equiv_monotone_comp_of_finite_setOf_le lam_s hfin
  let basis : HilbertBasis ℕ ℝ H := HilbertBasis.mk (b.orthonormal.comp e e.injective)
    (by rw [e.surjective.range_comp, b.dense_span])
  have hbasis (k : ℕ) : basis k = b (e k) := by
    simp only [basis, HilbertBasis.coe_mk, Function.comp_apply]
  have hiff (κ : ℝ) :
      (∃ w : V, w ≠ 0 ∧ ∀ v : V, B w v = κ * ⟪J w, J v⟫_ℝ) ↔ ∃ k, (lam_s ∘ e) k = κ := by
    refine ⟨fun ⟨w, hw_ne, hweq⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨u_s (e k), hu_ne (e k), fun v ↦ ?_⟩⟩
    · by_contra! hne
      have hJw_ne : J w ≠ 0 := hB.apply_ne_zero_of_forall_apply_eq_smul_inner J hw_ne hweq
      have horth (k : ℕ) : ⟪basis k, J w⟫_ℝ = 0 := by
        have hsym := hsymm w (u_s (e k))
        rw [hweq (u_s (e k)), heq_B (e k) w, hJu (e k), ← hb_coe, ← hbasis k,
          real_inner_comm (J w) (basis k)] at hsym
        rw [real_inner_comm]
        exact (mul_eq_mul_right_iff.1 hsym.symm).resolve_left (hne k)
      exact hJw_ne <| norm_eq_zero.1 <| sq_eq_zero_iff.1 <|
        (basis.hasSum_norm_sq_inner (J w)).unique <| by simp [horth]
    · rw [← hk, Function.comp_apply, heq_B (e k) v]
  refine ⟨basis, lam_s ∘ e, u_s ∘ e, fun k ↦ hlam_pos (e k), he_mono,
    tendsto_comp_atTop_of_finite_setOf_le hfin e.injective, fun k ↦ hu_ne (e k),
    fun k ↦ by rw [Function.comp_apply, hJu (e k), ← hb_coe, hbasis], fun k v ↦ ?_, hiff⟩
  rw [Function.comp_apply, Function.comp_apply, heq_B (e k) v, hJu (e k), ← hb_coe, hbasis]

private lemma constrained_rayleigh_le_of_hilbertBasis
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hsymm : ∀ u v : V, B u v = B v u) (hnonneg_B : ∀ w : V, 0 ≤ B w w)
    {J : V →L[ℝ] H} (basis : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ} (hlam_mono : Monotone lam)
    {u : ℕ → V} (hu_J : ∀ k, J (u k) = basis k)
    (hu_eq : ∀ (k : ℕ) (v : V), B (u k) v = lam k * ⟪basis k, J v⟫_ℝ)
    (n : ℕ) {v : V} (hv : ∀ i < n, ⟪J v, basis i⟫_ℝ = 0) : lam n * ‖J v‖ ^ 2 ≤ B v v := by
  let c : ℕ → ℝ := fun k ↦ ⟪basis k, J v⟫_ℝ
  have hB_orth (j k : ℕ) : B (u j) (u k) = if j = k then lam j else 0 := by
    rw [hu_eq j (u k), hu_J k]; by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, real_inner_self_eq_norm_sq, basis.orthonormal.1 j, one_pow, mul_one]
    · simp only [hjk, ↓reduceIte, basis.orthonormal.inner_eq_zero hjk, mul_zero]
  have hB_sum_left (N : ℕ) (w : V) :
      B (∑ k ∈ Finset.range N, c k • u k) w = ∑ k ∈ Finset.range N, c k * B (u k) w := by
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_apply, smul_eq_mul]
  have hpartial (N : ℕ) : lam n * (∑ k ∈ Finset.range N, (c k) ^ 2) ≤ B v v := by
    let S : V := ∑ k ∈ Finset.range N, c k • u k
    have hBSv : B S v = ∑ k ∈ Finset.range N, lam k * (c k) ^ 2 := by
      rw [hB_sum_left]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hu_eq k v]; change c k * (lam k * c k) = lam k * (c k) ^ 2; ring
    have hBSS : B S S = ∑ k ∈ Finset.range N, lam k * (c k) ^ 2 := by
      rw [hB_sum_left]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      dsimp only [S]; rw [map_sum, Finset.sum_eq_single j]
      · rw [map_smul, smul_eq_mul, hB_orth j j]; simp only [↓reduceIte]; ring
      · intro k _ hkj
        rw [map_smul, smul_eq_mul, hB_orth j k]; simp only [hkj.symm, ↓reduceIte, mul_zero]
      · exact fun hj' ↦ absurd hj hj'
    have hnonneg : 0 ≤ B (v - S) (v - S) := hnonneg_B (v - S)
    have hexp : B (v - S) (v - S) = B v v - 2 * B S v + B S S := by
      simp only [map_sub, sub_apply, hsymm v S]; ring
    rw [hexp, hBSv, hBSS] at hnonneg
    refine le_trans ?_ (by linarith : ∑ k ∈ Finset.range N, lam k * (c k) ^ 2 ≤ B v v)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    rcases lt_or_ge k n with hkn | hnk
    · rw [show c k = 0 from by dsimp only [c]; rw [real_inner_comm]; exact hv k hkn,
        zero_pow two_ne_zero, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hlam_mono hnk) (sq_nonneg _)
  have hparseval : HasSum (fun k ↦ (c k) ^ 2) (‖J v‖ ^ 2) :=
    (basis.hasSum_norm_sq_inner (J v)).congr_fun fun _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  exact le_of_tendsto' ((hparseval.tendsto_sum_nat).const_mul (lam n)) hpartial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}

/-- **Constrained Rayleigh quotient lower bound** for a variable-coefficient Steklov eigenbasis:
whenever `\gamma_\Omega v` is `L^2(\partial\Omega)`-orthogonal to `e_0, \dots, e_{n-1}`,
`\lambda_n \|\gamma_\Omega v\|_{L^2(\partial\Omega)}^2 \le a_{\alpha,\beta}(v, v)`. -/
theorem varSteklov_constrained_rayleigh_le
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {α β : WithLp 2 (ℝ × E) → ℝ} {α₀ Mα Lα β₀ Mβ : ℝ}
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ)
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2
      ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E)))))))
    {lam : ℕ → ℝ} (hlam_mono : Monotone lam) {u : ℕ → W1p volume Ω 2}
    (hu_tr : ∀ k, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb (u k) = basis k)
    (hu_eq : ∀ (k : ℕ) (v : W1p volume Ω 2),
      varSteklovFormL Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top (u k) v =
        lam k * ⟪basis k, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v⟫_ℝ)
    (n : ℕ) {v : W1p volume Ω 2}
    (hv : ∀ i < n,
      ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v, basis i⟫_ℝ = 0) :
    lam n * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v‖ ^ 2 ≤
      varSteklovFormL Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top v v :=
  constrained_rayleigh_le_of_hilbertBasis
    (varSteklovFormL_symm Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top)
    (fun w ↦ (mul_nonneg (lt_min hcoeff.1 hcoeff.2.2.2.1).le (sq_nonneg ‖w‖)).trans
      (min_mul_norm_sq_le_varSteklovFormL hcoeff w))
    basis hlam_mono hu_tr hu_eq n hv

/-- **Unconditional discrete variable-coefficient Steklov spectral resolution**: on any nonempty
bounded Lipschitz domain `\Omega \subset \mathbb{R} \times E` with `\dim E \ge 1` and elliptic
coefficients `(\alpha, \beta)`, there exist an orthonormal Hilbert basis `(e_k)_{k \in \mathbb{N}}`
of `L^2(\partial\Omega, \mu_{\partial\Omega})`, positive eigenvalues
`0 < \lambda_0 \le \lambda_1 \le \cdots \to +\infty`, and normalized eigenfunctions
`(u_k)_{k \in \mathbb{N}}` with `\gamma_\Omega u_k = e_k`, exhausting all variable-coefficient
Steklov eigenvalues and satisfying the constrained Rayleigh bound at every `n \in \mathbb{N}`. -/
theorem exists_hilbertBasis_nat_isVarSteklovEigenvalue [Nontrivial E]
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty)
    {α β : WithLp 2 (ℝ × E) → ℝ} {α₀ Mα Lα β₀ Mβ : ℝ}
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ) :
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2
        ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
          (frontier (Ω : Set (WithLp 2 (ℝ × E)))))))
      (lam : ℕ → ℝ) (u : ℕ → W1p volume Ω 2),
      (∀ k, 0 < lam k) ∧ Monotone lam ∧ Tendsto lam atTop atTop ∧
      (∀ k, IsNormalizedVarSteklovEigenpair hΩ hb hcoeff.memLp_alpha_top hcoeff.memLp_beta_top
        (lam k) (u k)) ∧
      (∀ k, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb (u k) = basis k) ∧
      (∀ (k : ℕ) (v : W1p volume Ω 2),
        varSteklovFormL Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top (u k) v =
          lam k * ⟪basis k, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v⟫_ℝ) ∧
      (∀ s : ℝ, IsVarSteklovEigenvalue hΩ hb hcoeff.memLp_alpha_top hcoeff.memLp_beta_top s ↔
        ∃ k, lam k = s) ∧
      (∀ (n : ℕ) (v : W1p volume Ω 2),
        (∀ i < n,
          ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v, basis i⟫_ℝ = 0) →
        lam n * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v‖ ^ 2 ≤
          varSteklovFormL Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top v v) := by
  refine (exists_nat_basis_variational_var (V := W1p volume Ω 2)
    (not_finiteDimensional_lp_frontier hΩ hb hne) (isCoercive_varSteklovFormL hcoeff)
    (W1p.isCompactOperator_frontierTrace hΩ hb) (W1p.denseRange_frontierTrace hΩ hb)
    (varSteklovFormL_symm Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top)).elim
    fun basis h ↦ h.elim fun lam h ↦ h.elim fun u h ↦ ?_
  rcases h with ⟨hpos, hmono, htendsto, _, hJu, heq, hiff⟩
  refine ⟨basis, lam, u, hpos, hmono, htendsto, fun k ↦ ?_, hJu, heq, hiff,
    fun n v hv ↦ varSteklov_constrained_rayleigh_le hΩ hb hcoeff basis hmono hJu heq n hv⟩
  refine ⟨by rw [hJu k]; exact basis.orthonormal.1 k, fun v ↦ ?_⟩
  rw [heq k v, hJu k]

end VariableSteklovSpectrum

/-! ### Weighted Green's first identity on bounded convex polyhedra -/

section WeightedPolyhedralGreen

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {ι : Type*}

/-- **Facet-by-facet weighted Green's first identity on bounded open convex polyhedra**: for
pairwise distinct unit outer normals `(\nu_i)_{i \in \iota}` cutting out a bounded open convex
polyhedron `\Omega = \mathrm{openPolyhedron}\,\nu\,c` with facets `\Gamma_i`, and for
`\alpha \in C^1(F; \mathbb{R})`, `u \in C^2(F; \mathbb{R})`, `v \in C^1(F; \mathbb{R})`,
`\int_\Omega (\alpha \langle \nabla u, \nabla v \rangle + v\,\mathrm{div}(\alpha \nabla u)) =
\sum_i \int_{\Gamma_i} v (\alpha \langle \nabla u, \nu_i \rangle)\,d\mathcal{H}^{n-1}`. -/
theorem setIntegral_openPolyhedron_weighted_green_first [Fintype ι] {ν : ι → F}
    (hν : ∀ i, ‖ν i‖ = 1) (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron ν c))
    {α u v : F → ℝ} (hα : ContDiff ℝ 1 α) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v) :
    ∫ x in openPolyhedron ν c,
        (α x * ⟪∇ u x, ∇ v x⟫_ℝ +
          v x * LinearMap.trace ℝ F (fderiv ℝ (fun y ↦ α y • ∇ u y) x : F →ₗ[ℝ] F)) =
      ∑ i : ι,
        ∫ x in polyhedronFacet ν c i,
          v x * (α x * ⟪∇ u x, ν i⟫_ℝ) ∂μHE[finrank ℝ F - 1] := by
  have hgrad_u : ContDiff ℝ 1 (∇ u) := contDiff_iff_contDiffAt.2 fun x ↦ by
    simpa only [iteratedGradientChain_zero] using
      contDiffAt_iteratedGradientChain (x := x) (m := 1) (j := 0) hu.contDiffAt (by norm_num)
  let G : F → F := fun y ↦ α y • ∇ u y
  have hG : ContDiff ℝ 1 G := hα.smul hgrad_u
  let Φ : F → F := fun x ↦ v x • G x
  have hΦ : ContDiff ℝ 1 Φ := hv.smul hG
  have hgg := setIntegral_openPolyhedron_trace_fderiv hν hdist c hbdd hΦ
  have hlhs : ∀ x : F, LinearMap.trace ℝ F (fderiv ℝ Φ x : F →ₗ[ℝ] F) =
      α x * ⟪∇ u x, ∇ v x⟫_ℝ + v x * LinearMap.trace ℝ F (fderiv ℝ G x : F →ₗ[ℝ] F) := by
    intro x
    let b := stdOrthonormalBasis ℝ F
    have hdΦ : HasFDerivAt Φ
        (v x • fderiv ℝ G x + (toDual ℝ F (∇ v x)).smulRight (G x)) x :=
      (hv.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt.smul
        (hG.differentiable one_ne_zero x).hasFDerivAt
    rw [hdΦ.fderiv, ContinuousLinearMap.toLinearMap_add, map_add, add_comm]
    have h1 : LinearMap.trace ℝ F ((v x • fderiv ℝ G x : F →L[ℝ] F) : F →ₗ[ℝ] F) =
        v x * LinearMap.trace ℝ F (fderiv ℝ G x : F →ₗ[ℝ] F) :=
      map_smul (LinearMap.trace ℝ F) (v x) (fderiv ℝ G x : F →ₗ[ℝ] F)
    have h2 : LinearMap.trace ℝ F (((toDual ℝ F (∇ v x)).smulRight (G x) : F →L[ℝ] F) :
        F →ₗ[ℝ] F) = α x * ⟪∇ u x, ∇ v x⟫_ℝ := by
      rw [LinearMap.trace_eq_sum_inner _ b]
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
        toDual_apply_apply, inner_smul_right]
      have hcomm : ∑ k, ⟪∇ v x, b k⟫_ℝ * ⟪b k, G x⟫_ℝ = ∑ k, ⟪G x, b k⟫_ℝ * ⟪b k, ∇ v x⟫_ℝ :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [real_inner_comm (∇ v x), real_inner_comm (G x), mul_comm]
      rw [hcomm, b.sum_inner_mul_inner]; dsimp only [G]; rw [real_inner_smul_left]
    rw [h1, h2]
  simp_rw [hlhs] at hgg; rw [hgg]
  exact Finset.sum_congr rfl fun i _ ↦
    setIntegral_congr_fun (measurableSet_polyhedronFacet ν c i) fun _ _ ↦ by
      simp only [Φ, G, real_inner_smul_left]

end WeightedPolyhedralGreen

/-! ### Concrete positive and negative witnesses -/

section ConcreteWitnesses

/-- Concrete non-constant affine witness for `IsEllipticSteklovCoeff` on the planar Euclidean unit
disc `unitDisc`: `\alpha(x_1, x_2) = 2 + x_1` and `\beta(x_1, x_2) = 3 + x_1` satisfy
`1 \le \alpha \le 3`, `L_\alpha = 1`, and `2 \le \beta \le 4`. -/
theorem isEllipticSteklovCoeff_unitDisc_affine :
    IsEllipticSteklovCoeff unitDisc
      (fun x : WithLp 2 (ℝ × ℝ) ↦ 2 + (WithLp.ofLp x).1)
      (fun x : WithLp 2 (ℝ × ℝ) ↦ 3 + (WithLp.ofLp x).1)
      1 3 1 2 4 := by
  have hfst_cont : Continuous (fun x : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp x).1) :=
    (WithLp.fstL 2 ℝ ℝ ℝ).continuous
  have habs_le : ∀ x : WithLp 2 (ℝ × ℝ), |(WithLp.ofLp x).1| ≤ ‖x‖ := fun x ↦ by
    rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs, sq_nonneg]
  have hx_lt : ∀ᵐ x ∂volume.restrict (unitDisc : Set (WithLp 2 (ℝ × ℝ))),
      |(WithLp.ofLp x).1| < 1 :=
    (ae_restrict_mem unitDisc.isOpen.measurableSet).mono fun x hx ↦
      (habs_le x).trans_lt (by simpa [coe_unitDisc, mem_ball, dist_zero_right] using hx)
  refine ⟨by norm_num, by norm_num, zero_le_one, by norm_num, by norm_num,
    (continuous_const.add hfst_cont).aestronglyMeasurable,
    (continuous_const.add hfst_cont).aestronglyMeasurable,
    hx_lt.mono fun _ hx1 ↦ ⟨by linarith [(abs_lt.mp hx1).1], by linarith [(abs_lt.mp hx1).2]⟩,
    hx_lt.mono fun _ hx1 ↦ ⟨by linarith [(abs_lt.mp hx1).1], by linarith [(abs_lt.mp hx1).2]⟩,
    fun x _ y _ ↦ ?_⟩
  simpa [WithLp.ofLp_sub] using habs_le (x - y)

/-- Concrete positive spectral witness: on `unitDisc` with the non-constant affine elliptic
coefficients `\alpha(x) = 2 + x_1`, `\beta(x) = 3 + x_1`, there exists a strictly positive
variable-coefficient Steklov eigenvalue. -/
theorem exists_pos_isVarSteklovEigenvalue_unitDisc_affine :
    ∃ lam > 0, IsVarSteklovEigenvalue
      (isLipschitzDomainWith_unitDisc (L := 1) one_pos) isBounded_unitDisc
      isEllipticSteklovCoeff_unitDisc_affine.memLp_alpha_top
      isEllipticSteklovCoeff_unitDisc_affine.memLp_beta_top lam := by
  obtain ⟨_, lam, _, hpos, _, _, _, _, _, hiff, _⟩ :=
    exists_hilbertBasis_nat_isVarSteklovEigenvalue
      (isLipschitzDomainWith_unitDisc (L := 1) one_pos) isBounded_unitDisc ⟨0, by simp⟩
      isEllipticSteklovCoeff_unitDisc_affine
  exact ⟨lam 0, hpos 0, (hiff (lam 0)).2 ⟨0, rfl⟩⟩

/-- Concrete negative spectral witness: no nonpositive real number `\lambda \le 0` is a
variable-coefficient Steklov eigenvalue on `unitDisc` for the affine elliptic coefficients
`\alpha(x) = 2 + x_1`, `\beta(x) = 3 + x_1`. -/
theorem not_isVarSteklovEigenvalue_nonpos_unitDisc_affine {lam : ℝ} (hlam : lam ≤ 0) :
    ¬ IsVarSteklovEigenvalue
      (isLipschitzDomainWith_unitDisc (L := 1) one_pos) isBounded_unitDisc
      isEllipticSteklovCoeff_unitDisc_affine.memLp_alpha_top
      isEllipticSteklovCoeff_unitDisc_affine.memLp_beta_top lam :=
  fun ⟨_, hu⟩ ↦ not_lt_of_ge hlam (hu.pos_eigenvalue isEllipticSteklovCoeff_unitDisc_affine)

/-- Concrete positive and non-degenerate negative separation witness for
`IsVarSteklovEigenfunction` on `unitDisc` with the affine elliptic coefficients
`\alpha(x) = 2 + x_1`, `\beta(x) = 3 + x_1`: there exist both a variable-coefficient Steklov
eigenfunction at a positive eigenvalue and a nonzero `u \in H^1(unitDisc)` that is not a
variable-coefficient Steklov eigenfunction for any `\lambda \in \mathbb{R}`. -/
theorem exists_isVarSteklovEigenfunction_and_not_unitDisc_affine :
    (∃ lam > 0, ∃ u : W1p volume unitDisc 2,
      IsVarSteklovEigenfunction (isLipschitzDomainWith_unitDisc (L := 1) one_pos)
        isBounded_unitDisc isEllipticSteklovCoeff_unitDisc_affine.memLp_alpha_top
        isEllipticSteklovCoeff_unitDisc_affine.memLp_beta_top lam u) ∧
      (∃ u : W1p volume unitDisc 2, u ≠ 0 ∧ ∀ lam : ℝ,
        ¬ IsVarSteklovEigenfunction (isLipschitzDomainWith_unitDisc (L := 1) one_pos)
          isBounded_unitDisc isEllipticSteklovCoeff_unitDisc_affine.memLp_alpha_top
          isEllipticSteklovCoeff_unitDisc_affine.memLp_beta_top lam u) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨lam, hpos, u, hu⟩ := exists_pos_isVarSteklovEigenvalue_unitDisc_affine
    exact ⟨lam, hpos, u, hu⟩
  · obtain ⟨w, hw_val⟩ :=
      W1p0.exists_value_ne_zero (mu := volume) (Omega := unitDisc) (p := 2) ⟨0, by simp⟩
    have hw_ne : (w : W1p volume unitDisc 2) ≠ 0 := fun h0 ↦
      hw_val (by rw [h0, ← W1p.valueL_apply, map_zero])
    refine ⟨(w : W1p volume unitDisc 2), hw_ne, fun lam hlam ↦ ?_⟩
    have htr : W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top
        (isLipschitzDomainWith_unitDisc (L := 1) one_pos) isBounded_unitDisc
        (w : W1p volume unitDisc 2) = 0 :=
      (W1p.mem_w1p0Submodule_iff_frontierTrace_eq_zero (p := 2) ENNReal.ofNat_ne_top
        (isLipschitzDomainWith_unitDisc (L := 1) one_pos) isBounded_unitDisc _).1
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 w.2)
    exact hlam.frontierTrace_ne_zero isEllipticSteklovCoeff_unitDisc_affine htr

/-- Concrete positive and non-degenerate negative separation witness for
`IsNormalizedVarSteklovEigenpair` on `unitDisc` with the affine elliptic coefficients
`\alpha(x) = 2 + x_1`, `\beta(x) = 3 + x_1`: there exist both a normalized eigenpair at a positive
eigenvalue and a nonzero `u \in H^1(unitDisc)` that fails `IsNormalizedVarSteklovEigenpair` for
every `\lambda \in \mathbb{R}`. -/
theorem exists_isNormalizedVarSteklovEigenpair_and_not_unitDisc_affine :
    (∃ lam > 0, ∃ u : W1p volume unitDisc 2,
      IsNormalizedVarSteklovEigenpair (isLipschitzDomainWith_unitDisc (L := 1) one_pos)
        isBounded_unitDisc isEllipticSteklovCoeff_unitDisc_affine.memLp_alpha_top
        isEllipticSteklovCoeff_unitDisc_affine.memLp_beta_top lam u) ∧
      (∃ u : W1p volume unitDisc 2, u ≠ 0 ∧ ∀ lam : ℝ,
        ¬ IsNormalizedVarSteklovEigenpair (isLipschitzDomainWith_unitDisc (L := 1) one_pos)
          isBounded_unitDisc isEllipticSteklovCoeff_unitDisc_affine.memLp_alpha_top
          isEllipticSteklovCoeff_unitDisc_affine.memLp_beta_top lam u) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨_, lam, u, hpos, _, _, hnorm, _, _, _, _⟩ :=
      exists_hilbertBasis_nat_isVarSteklovEigenvalue
        (isLipschitzDomainWith_unitDisc (L := 1) one_pos) isBounded_unitDisc ⟨0, by simp⟩
        isEllipticSteklovCoeff_unitDisc_affine
    exact ⟨lam 0, hpos 0, u 0, hnorm 0⟩
  · obtain ⟨w, hw_val⟩ :=
      W1p0.exists_value_ne_zero (mu := volume) (Omega := unitDisc) (p := 2) ⟨0, by simp⟩
    have hw_ne : (w : W1p volume unitDisc 2) ≠ 0 := fun h0 ↦
      hw_val (by rw [h0, ← W1p.valueL_apply, map_zero])
    refine ⟨(w : W1p volume unitDisc 2), hw_ne, fun lam hlam ↦ ?_⟩
    have htr : W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top
        (isLipschitzDomainWith_unitDisc (L := 1) one_pos) isBounded_unitDisc
        (w : W1p volume unitDisc 2) = 0 :=
      (W1p.mem_w1p0Submodule_iff_frontierTrace_eq_zero (p := 2) ENNReal.ofNat_ne_top
        (isLipschitzDomainWith_unitDisc (L := 1) one_pos) isBounded_unitDisc _).1
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 w.2)
    exact hlam.frontierTrace_ne_zero htr

/-- Concrete non-constant affine witness for `IsLipschitzReactionCoeff` on `unitDisc`:
`\beta(x_1, x_2) = 3 + x_1` is `1`-Lipschitz on `unitDisc`. -/
theorem isLipschitzReactionCoeff_unitDisc_affine :
    IsLipschitzReactionCoeff unitDisc (fun x : WithLp 2 (ℝ × ℝ) ↦ 3 + (WithLp.ofLp x).1) 1 := by
  refine ⟨zero_le_one, fun x _ y _ ↦ ?_⟩
  have habs_le : ∀ z : WithLp 2 (ℝ × ℝ), |(WithLp.ofLp z).1| ≤ ‖z‖ := fun z ↦ by
    rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs, sq_nonneg]
  simpa [WithLp.ofLp_sub] using habs_le (x - y)

/-- Concrete negative witness for `IsEllipticSteklovCoeff`: on every nonempty open set `\Omega`,
the degenerate zero coefficients `\alpha = \beta = 0` fail `IsEllipticSteklovCoeff`. -/
theorem not_isEllipticSteklovCoeff_zero {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {Ω : Opens X} (hne : (Ω : Set X).Nonempty) (α₀ Mα Lα β₀ Mβ : ℝ) :
    ¬ IsEllipticSteklovCoeff Ω (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) α₀ Mα Lα β₀ Mβ := by
  intro h
  have hpos : 0 < volume.restrict (Ω : Set X) univ := by
    rw [Measure.restrict_apply_univ]; exact Ω.isOpen.measure_pos volume hne
  have : NeZero (volume.restrict (Ω : Set X)) := ⟨fun hz ↦ by simp [hz] at hpos⟩
  obtain ⟨_, hx⟩ := h.2.2.2.2.2.2.2.1.exists; linarith [h.1, hx.1]

/-- Concrete negative witness for `IsLipschitzReactionCoeff`: the discontinuous step reaction
coefficient `\mathbf{1}_{\{x_1 > 0\}}` on `unitDisc` fails `IsLipschitzReactionCoeff` for every
`L_\beta \in \mathbb{R}`. -/
theorem not_isLipschitzReactionCoeff_unitDisc_step (Lβ : ℝ) :
    ¬ IsLipschitzReactionCoeff unitDisc
      (fun x : WithLp 2 (ℝ × ℝ) ↦ if 0 < (WithLp.ofLp x).1 then (1 : ℝ) else 0) Lβ := by
  intro ⟨hL, hlip⟩
  set ε : ℝ := 1 / (2 * (Lβ + 1))
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < 1 := (div_lt_one (by linarith)).2 (by linarith)
  let p : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (ε, 0)
  have hp_norm : ‖p‖ = ε := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hε_pos.le, WithLp.prod_norm_sq_eq_of_L2]
    simp [p, Real.norm_eq_abs, sq_abs]
  have hp_mem : p ∈ (unitDisc : Set (WithLp 2 (ℝ × ℝ))) := by
    simpa [coe_unitDisc, mem_ball, dist_zero_right, hp_norm] using hε_lt
  have hstep := hlip p hp_mem 0 (by simp [coe_unitDisc])
  have h0_fst : (WithLp.ofLp (0 : WithLp 2 (ℝ × ℝ))).1 = 0 := rfl
  simp only [p, hε_pos, ↓reduceIte, h0_fst, lt_irrefl, sub_zero, abs_one] at hstep
  rw [hp_norm] at hstep
  have hmul : Lβ * ε < 1 := by
    dsimp only [ε]; rw [mul_one_div, div_lt_one (by linarith)]; linarith
  linarith

/-- Sharpness of strict ellipticity: on every nonempty open set `\Omega \subseteq X`, setting
`\alpha \equiv 0` and `\beta \equiv 0` destroys coercivity of `varSteklovFormL`. -/
theorem not_isCoercive_varSteklovFormL_zero {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {Ω : Opens X} (hne : (Ω : Set X).Nonempty) :
    ¬ IsCoercive (varSteklovFormL Ω (memLp_top_const (0 : ℝ)) (memLp_top_const (0 : ℝ))) := by
  rintro ⟨c, hc, hle⟩
  obtain ⟨w, hw_val⟩ := W1p0.exists_value_ne_zero (mu := volume) (Omega := Ω) (p := 2) hne
  have hw_ne : (w : W1p volume Ω 2) ≠ 0 := fun h0 ↦
    hw_val (by rw [h0, ← W1p.valueL_apply, map_zero])
  have hzero : varSteklovFormL Ω (memLp_top_const (0 : ℝ)) (memLp_top_const (0 : ℝ))
      (w : W1p volume Ω 2) (w : W1p volume Ω 2) = 0 := by rw [varSteklovFormL_apply]; simp
  linarith [hle (w : W1p volume Ω 2),
    mul_pos (mul_pos hc (norm_pos_iff.mpr hw_ne)) (norm_pos_iff.mpr hw_ne)]

end ConcreteWitnesses

end TauCeti

end
