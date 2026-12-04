module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Perturbation of Simple Self-Adjoint Eigenvalues

This module establishes the Fréchet-differentiable (Kato–Rellich) perturbation theory for a
simple eigenvalue of a self-adjoint bounded linear operator on a real Hilbert space, together with
the Hellmann–Feynman derivative formula, its one-parameter specialization, positive square-root
and finite-sum corollaries, and concrete finite-dimensional non-vacuity and sharpness witnesses.

## Main Definitions and Results

- `ContinuousLinearMap.IsSimpleSelfAdjointEigenvalue`: predicate characterizing a simple
  self-adjoint eigenpair `(μ, v₀)` of a bounded operator `T : H →L[ℝ] H` with Fredholm range
  condition `ran(T - μ I) = (ℝ v₀)ᗮ`.
- `ContinuousLinearMap.isSimpleSelfAdjointEigenvalue_of_finiteDimensional`: automatic
  verification of the range condition in finite dimensions via rank-nullity.
- `ContinuousLinearMap.borderedEigenOperator` and
  `ContinuousLinearMap.isInvertible_borderedEigenOperator`: invertibility of the bordered
  operator `(h, c) ↦ ((T - μ I) h - c v₀, ⟪v₀, h⟫)`.
- `ContinuousLinearMap.exists_hasStrictFDerivAt_simple_eigenpair`: Banach-space implicit-function
  theorem for simple self-adjoint eigenpairs with the Hellmann–Feynman derivative formula and
  local uniqueness.
- `ContinuousLinearMap.exists_hasStrictDerivAt_simple_eigenpair`: one-parameter specialization.
- `ContinuousLinearMap.exists_hasStrictFDerivAt_simple_sqrt_eigenvalue`: strict Fréchet
  differentiability of the positive square root of a strictly positive simple eigenvalue.
- `ContinuousLinearMap.exists_hasStrictFDerivAt_sum_simple_eigenvalues`: strict Fréchet
  differentiability of a finite sum of simple eigenvalues.
- `ContinuousLinearMap.simple_eigenpair_diag_two_witness` and
  `ContinuousLinearMap.not_simple_and_not_differentiableAt_top_eigenvalue_diag_two`: concrete
  non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

open scoped Topology RealInnerProductSpace
open Filter

public section

namespace ContinuousLinearMap

section Basic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A pair `(μ, v₀)` is a simple self-adjoint eigenpair of a bounded linear operator
`T : H →L[ℝ] H` when `T` is self-adjoint, `v₀` is a unit eigenvector with eigenvalue `μ`,
the `μ`-eigenspace is spanned by `v₀`, and the shifted operator `T - μ • 1` maps `H` onto the
orthogonal complement of `v₀`. -/
def IsSimpleSelfAdjointEigenvalue (T : H →L[ℝ] H) (μ : ℝ) (v₀ : H) : Prop :=
  IsSelfAdjoint T ∧
    ‖v₀‖ = 1 ∧
    T v₀ = μ • v₀ ∧
    (∀ h : H, T h = μ • h → ∃ c : ℝ, h = c • v₀) ∧
    (∀ w : H, ⟪v₀, w⟫ = 0 → ∃ h : H, (T - μ • 1) h = w)

/-- Unapplied definitional unfolding of `IsSimpleSelfAdjointEigenvalue`. -/
theorem isSimpleSelfAdjointEigenvalue_def :
    (IsSimpleSelfAdjointEigenvalue (H := H)) = fun T μ v₀ ↦
      IsSelfAdjoint T ∧
        ‖v₀‖ = 1 ∧
        T v₀ = μ • v₀ ∧
        (∀ h : H, T h = μ • h → ∃ c : ℝ, h = c • v₀) ∧
        (∀ w : H, ⟪v₀, w⟫ = 0 → ∃ h : H, (T - μ • 1) h = w) := by
  rfl

/-- Characterization of `IsSimpleSelfAdjointEigenvalue` by its five defining conditions. -/
theorem isSimpleSelfAdjointEigenvalue_iff (T : H →L[ℝ] H) (μ : ℝ) (v₀ : H) :
    IsSimpleSelfAdjointEigenvalue T μ v₀ ↔
      IsSelfAdjoint T ∧
        ‖v₀‖ = 1 ∧
        T v₀ = μ • v₀ ∧
        (∀ h : H, T h = μ • h → ∃ c : ℝ, h = c • v₀) ∧
        (∀ w : H, ⟪v₀, w⟫ = 0 → ∃ h : H, (T - μ • 1) h = w) := by
  rfl

private theorem inner_apply_of_isSelfAdjoint {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) (x y : H) :
    ⟪T x, y⟫ = ⟪x, T y⟫ := by
  have hsymm : T.IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT
  exact hsymm x y

private theorem inner_sub_smul_apply {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) (μ : ℝ) (x y : H) :
    ⟪(T - μ • 1) x, y⟫ = ⟪x, (T - μ • 1) y⟫ := by
  simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial]
  rw [inner_apply_of_isSelfAdjoint hT x y]

private theorem inner_eigenvector_sub_smul {T : H →L[ℝ] H} {μ : ℝ} {v₀ : H}
    (hT : IsSelfAdjoint T) (heig : T v₀ = μ • v₀) (h : H) :
    ⟪v₀, (T - μ • 1) h⟫ = 0 := by
  rw [← inner_sub_smul_apply hT μ v₀ h]
  simp [heig]

/-- In a finite-dimensional real inner product space, the Fredholm range condition
`ran(T - μ I) = (ℝ v₀)ᗮ` holds automatically for any self-adjoint operator `T` with a
one-dimensional `μ`-eigenspace spanned by a unit vector `v₀`. -/
theorem isSimpleSelfAdjointEigenvalue_of_finiteDimensional
    [FiniteDimensional ℝ H]
    {T : H →L[ℝ] H} {μ : ℝ} {v₀ : H}
    (hsa : IsSelfAdjoint T)
    (hv₀ : ‖v₀‖ = 1)
    (heig : T v₀ = μ • v₀)
    (hsimple : ∀ h : H, T h = μ • h → ∃ c : ℝ, h = c • v₀) :
    IsSimpleSelfAdjointEigenvalue T μ v₀ := by
  refine ⟨hsa, hv₀, heig, hsimple, ?_⟩
  set S : H →ₗ[ℝ] H := (T - μ • 1).toLinearMap
  have hle : LinearMap.range S ≤ (LinearMap.ker S)ᗮ := by
    rintro y ⟨x, rfl⟩ z hz
    rw [LinearMap.mem_ker] at hz
    have hSz : (T - μ • 1) z = 0 := hz
    change ⟪z, (T - μ • 1) x⟫ = 0
    rw [← inner_sub_smul_apply hsa μ z x, hSz, inner_zero_left]
  have hrank : Module.finrank ℝ (LinearMap.range S) + Module.finrank ℝ (LinearMap.ker S) =
      Module.finrank ℝ H :=
    LinearMap.finrank_range_add_finrank_ker S
  have horth : Module.finrank ℝ (LinearMap.ker S) + Module.finrank ℝ (LinearMap.ker S)ᗮ =
      Module.finrank ℝ H :=
    Submodule.finrank_add_finrank_orthogonal (LinearMap.ker S)
  have hfin : Module.finrank ℝ (LinearMap.range S) = Module.finrank ℝ (LinearMap.ker S)ᗮ := by
    omega
  have hrange : LinearMap.range S = (LinearMap.ker S)ᗮ :=
    Submodule.eq_of_le_of_finrank_eq hle hfin
  intro w hw
  have hw_orth : w ∈ (LinearMap.ker S)ᗮ := by
    intro z hz
    rw [LinearMap.mem_ker] at hz
    have hTz : T z = μ • z := sub_eq_zero.mp hz
    rcases hsimple z hTz with ⟨c, rfl⟩
    rw [inner_smul_left, conj_trivial, hw, mul_zero]
  rw [← hrange] at hw_orth
  exact hw_orth

omit [CompleteSpace H] in
/-- The bordered linear operator `(h, c) ↦ ((T - μ • 1) h - c • v₀, ⟪v₀, h⟫)` associated with an
approximate eigenpair `(μ, v₀)` of `T`. -/
noncomputable def borderedEigenOperator (T : H →L[ℝ] H) (μ : ℝ) (v₀ : H) :
    (H × ℝ) →L[ℝ] (H × ℝ) :=
  (((T - μ • 1).comp (fst ℝ H ℝ)) - ((snd ℝ H ℝ).smulRight v₀)).prod
    ((innerSL ℝ v₀).comp (fst ℝ H ℝ))

omit [CompleteSpace H] in
/-- Unapplied definitional unfolding of `borderedEigenOperator`. -/
theorem borderedEigenOperator_def :
    (borderedEigenOperator (H := H)) = fun T μ v₀ ↦
      (((T - μ • 1).comp (fst ℝ H ℝ)) - ((snd ℝ H ℝ).smulRight v₀)).prod
        ((innerSL ℝ v₀).comp (fst ℝ H ℝ)) := by
  rfl

omit [CompleteSpace H] in
/-- Pointwise evaluation of `borderedEigenOperator`. -/
@[simp]
theorem borderedEigenOperator_apply (T : H →L[ℝ] H) (μ : ℝ) (v₀ : H) (p : H × ℝ) :
    borderedEigenOperator T μ v₀ p = ((T - μ • 1) p.1 - p.2 • v₀, ⟪v₀, p.1⟫) := by
  rfl

/-- If `(μ, v₀)` is a simple self-adjoint eigenpair of `T`, then the bordered operator
`borderedEigenOperator T μ v₀` is a continuous linear isomorphism (hence invertible). -/
theorem isInvertible_borderedEigenOperator
    {T : H →L[ℝ] H} {μ : ℝ} {v₀ : H}
    (hsimple : IsSimpleSelfAdjointEigenvalue T μ v₀) :
    (borderedEigenOperator T μ v₀).IsInvertible := by
  rcases hsimple with ⟨hsa, hv₀, heig, hker, hrange⟩
  have hv₀_sq : ⟪v₀, v₀⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hv₀, one_pow]
  set L := borderedEigenOperator T μ v₀
  have hinj : L.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨h, c⟩ hp
    rw [LinearMap.mem_ker] at hp
    have hp' : ((T - μ • 1) h - c • v₀, ⟪v₀, h⟫) = (0, 0) := hp
    rcases Prod.mk.inj hp' with ⟨h1, h2⟩
    have hc : c = 0 := by
      have h0 : ⟪v₀, (T - μ • 1) h - c • v₀⟫ = 0 := by rw [h1, inner_zero_right]
      rw [inner_sub_right, inner_eigenvector_sub_smul hsa heig h,
        inner_smul_right, hv₀_sq, mul_one, zero_sub, neg_eq_zero] at h0
      exact h0
    subst hc
    simp only [zero_smul, sub_zero] at h1
    have hTh : T h = μ • h := sub_eq_zero.mp h1
    rcases hker h hTh with ⟨d, rfl⟩
    rw [inner_smul_right, hv₀_sq, mul_one] at h2
    subst h2
    simp
  have hsurj : L.range = ⊤ := by
    rw [Submodule.eq_top_iff']
    rintro ⟨y, s⟩
    set c : ℝ := -⟪v₀, y⟫
    set w : H := y + c • v₀
    have hw : ⟪v₀, w⟫ = 0 := by
      simp [w, c, inner_add_right, inner_smul_right, hv₀]
    rcases hrange w hw with ⟨h₁, hh₁⟩
    set h : H := h₁ + (s - ⟪v₀, h₁⟫) • v₀
    refine ⟨(h, c), ?_⟩
    apply Prod.ext
    · change (T - μ • 1) h - c • v₀ = y
      have hTv₀ : (T - μ • 1) v₀ = 0 := by simp [heig]
      simp [h, map_add, map_smul, hh₁, hTv₀, w]
    · change ⟪v₀, h⟫ = s
      simp [h, inner_add_right, inner_smul_right, hv₀]
  let e : (H × ℝ) ≃L[ℝ] (H × ℝ) := ContinuousLinearEquiv.ofBijective L hinj hsurj
  exact ContinuousLinearMap.isInvertible_equiv (f := e)

end Basic

section Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem norm_eq_one_iff_inner_eq_one (v : H) :
    ‖v‖ = 1 ↔ (1 / 2 : ℝ) * (⟪v, v⟫ - 1) = 0 := by
  rw [real_inner_self_eq_norm_sq]
  constructor
  · intro hv
    rw [hv]
    norm_num
  · intro h
    have hsq : ‖v‖ ^ 2 = 1 := by linarith
    have hnn : 0 ≤ ‖v‖ := norm_nonneg v
    nlinarith

omit [CompleteSpace E] [CompleteSpace H] in
private theorem hasStrictFDerivAt_eigenResidual
    {T : E → (H →L[ℝ] H)} {T' : E →L[ℝ] (H →L[ℝ] H)} {a₀ : E} {μ₀ : ℝ} {v₀ : H}
    (hT : HasStrictFDerivAt T T' a₀) :
    let F : E × (H × ℝ) → H × ℝ :=
      fun p ↦ (T p.1 p.2.1 - p.2.2 • p.2.1, (1 / 2 : ℝ) * (⟪p.2.1, p.2.1⟫ - 1))
    let F' : E × (H × ℝ) →L[ℝ] H × ℝ :=
      (((T'.flip v₀).comp (fst ℝ E (H × ℝ))).prod 0) +
        (borderedEigenOperator (T a₀) μ₀ v₀).comp (snd ℝ E (H × ℝ))
    HasStrictFDerivAt F F' (a₀, (v₀, μ₀)) := by
  intro F F'
  let p₁ : E × (H × ℝ) →L[ℝ] E := fst ℝ E (H × ℝ)
  let p₂ : E × (H × ℝ) →L[ℝ] H × ℝ := snd ℝ E (H × ℝ)
  let pv : E × (H × ℝ) →L[ℝ] H := (fst ℝ H ℝ).comp p₂
  let pμ : E × (H × ℝ) →L[ℝ] ℝ := (snd ℝ H ℝ).comp p₂
  have hT_comp : HasStrictFDerivAt (fun p : E × (H × ℝ) ↦ T p.1) (T'.comp p₁) (a₀, (v₀, μ₀)) :=
    hT.comp (a₀, (v₀, μ₀)) p₁.hasStrictFDerivAt
  have hv_comp : HasStrictFDerivAt (fun p : E × (H × ℝ) ↦ p.2.1) pv (a₀, (v₀, μ₀)) :=
    pv.hasStrictFDerivAt
  have hμ_comp : HasStrictFDerivAt (fun p : E × (H × ℝ) ↦ p.2.2) pμ (a₀, (v₀, μ₀)) :=
    pμ.hasStrictFDerivAt
  have hTv : HasStrictFDerivAt (fun p : E × (H × ℝ) ↦ T p.1 p.2.1)
      ((T a₀).comp pv + (T'.comp p₁).flip v₀) (a₀, (v₀, μ₀)) :=
    hT_comp.clm_apply hv_comp
  have hμv : HasStrictFDerivAt (fun p : E × (H × ℝ) ↦ p.2.2 • p.2.1)
      (μ₀ • pv + pμ.smulRight v₀) (a₀, (v₀, μ₀)) :=
    hμ_comp.smul hv_comp
  have hF₁ : HasStrictFDerivAt (fun p : E × (H × ℝ) ↦ T p.1 p.2.1 - p.2.2 • p.2.1)
      (((T a₀).comp pv + (T'.comp p₁).flip v₀) - (μ₀ • pv + pμ.smulRight v₀))
      (a₀, (v₀, μ₀)) :=
    hTv.sub hμv
  have hinner : HasStrictFDerivAt (fun p : E × (H × ℝ) ↦ ⟪p.2.1, p.2.1⟫)
      ((fderivInnerCLM ℝ (v₀, v₀)).comp (pv.prod pv)) (a₀, (v₀, μ₀)) :=
    hv_comp.inner ℝ hv_comp
  have hF₂ : HasStrictFDerivAt (fun p : E × (H × ℝ) ↦ (1 / 2 : ℝ) * (⟪p.2.1, p.2.1⟫ - 1))
      ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (v₀, v₀)).comp (pv.prod pv))) (a₀, (v₀, μ₀)) :=
    (hinner.sub_const 1).const_mul (1 / 2 : ℝ)
  have hprod : HasStrictFDerivAt F
      ((((T a₀).comp pv + (T'.comp p₁).flip v₀) - (μ₀ • pv + pμ.smulRight v₀)).prod
        ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (v₀, v₀)).comp (pv.prod pv))))
      (a₀, (v₀, μ₀)) :=
    hF₁.prodMk hF₂
  convert hprod using 1
  apply ContinuousLinearMap.ext
  rintro ⟨da, h, c⟩
  apply Prod.ext
  · simp [F', p₁, p₂, pv, pμ, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  · simp only [F', borderedEigenOperator_apply, comp_apply, add_apply, prod_apply,
      zero_apply, smul_apply, fderivInnerCLM_apply, p₂, pv, Prod.snd_add, zero_add]
    change ⟪v₀, h⟫ = (1 / 2 : ℝ) • (⟪v₀, h⟫ + ⟪h, v₀⟫)
    rw [real_inner_comm h v₀, smul_eq_mul]
    ring

/-- **Kato's Simple Eigenvalue Perturbation Theorem (Banach parameter space).**
Let `T : E → (H →L[ℝ] H)` be strictly Fréchet differentiable at `a₀` with derivative `T'`, and
suppose `(μ₀, v₀)` is a simple self-adjoint eigenpair of `T a₀`. Then there exist locally unique
maps `v : E → H` and `μ : E → ℝ` passing through `(v₀, μ₀)` at `a₀` such that `(μ a, v a)` is a
normalized eigenpair of `T a` near `a₀`, both `v` and `μ` are strictly Fréchet differentiable at
`a₀`, and the eigenvalue derivative obeys the Hellmann–Feynman formula
`dμ(a₀)(da) = ⟪v₀, T'(da) v₀⟫`. -/
theorem exists_hasStrictFDerivAt_simple_eigenpair
    {T : E → (H →L[ℝ] H)} {T' : E →L[ℝ] (H →L[ℝ] H)} {a₀ : E} {μ₀ : ℝ} {v₀ : H}
    (hT : HasStrictFDerivAt T T' a₀)
    (hsimple : IsSimpleSelfAdjointEigenvalue (T a₀) μ₀ v₀) :
    ∃ (v : E → H) (μ : E → ℝ) (v' : E →L[ℝ] H),
      v a₀ = v₀ ∧
      μ a₀ = μ₀ ∧
      (∀ᶠ a in 𝓝 a₀, T a (v a) = μ a • v a ∧ ‖v a‖ = 1) ∧
      HasStrictFDerivAt v v' a₀ ∧
      HasStrictFDerivAt μ ((innerSL ℝ v₀).comp (T'.flip v₀)) a₀ ∧
      (∀ᶠ p : E × (H × ℝ) in 𝓝 (a₀, (v₀, μ₀)),
        T p.1 p.2.1 = p.2.2 • p.2.1 ∧ ‖p.2.1‖ = 1 → p.2.1 = v p.1 ∧ p.2.2 = μ p.1) := by
  let F : E × (H × ℝ) → H × ℝ :=
    fun p ↦ (T p.1 p.2.1 - p.2.2 • p.2.1, (1 / 2 : ℝ) * (⟪p.2.1, p.2.1⟫ - 1))
  let L : (H × ℝ) →L[ℝ] (H × ℝ) := borderedEigenOperator (T a₀) μ₀ v₀
  let F' : E × (H × ℝ) →L[ℝ] H × ℝ :=
    (((T'.flip v₀).comp (fst ℝ E (H × ℝ))).prod 0) + L.comp (snd ℝ E (H × ℝ))
  have hF : HasStrictFDerivAt F F' (a₀, (v₀, μ₀)) :=
    hasStrictFDerivAt_eigenResidual hT
  have hF'_inr : F' ∘L inr ℝ E (H × ℝ) = L := by
    apply ContinuousLinearMap.ext
    rintro ⟨h, c⟩
    simp [F', L]
  have hF'_inl : F' ∘L inl ℝ E (H × ℝ) = (T'.flip v₀).prod 0 := by
    apply ContinuousLinearMap.ext
    intro da
    simp [F', L]
  have hL_inv' : L.IsInvertible := isInvertible_borderedEigenOperator hsimple
  have hL_inv : (F' ∘L inr ℝ E (H × ℝ)).IsInvertible := by
    rw [hF'_inr]
    exact hL_inv'
  let g : E → H × ℝ := hF.implicitFunctionOfProdDomain hL_inv
  let g' : E →L[ℝ] H × ℝ := -(F' ∘L inr ℝ E (H × ℝ)).inverse ∘L (F' ∘L inl ℝ E (H × ℝ))
  have hg_deriv : HasStrictFDerivAt g g' a₀ :=
    hF.hasStrictFDerivAt_implicitFunctionOfProdDomain hL_inv
  have hF_zero : F (a₀, (v₀, μ₀)) = (0, 0) := by
    rcases hsimple with ⟨_, hv₀, heig, _, _⟩
    apply Prod.ext
    · exact sub_eq_zero.mpr heig
    · exact (norm_eq_one_iff_inner_eq_one v₀).mp hv₀
  have hF_iff : ∀ p : E × (H × ℝ),
      F p = F (a₀, (v₀, μ₀)) ↔ T p.1 p.2.1 = p.2.2 • p.2.1 ∧ ‖p.2.1‖ = 1 := by
    intro p
    rw [hF_zero, Prod.ext_iff]
    exact and_congr sub_eq_zero (norm_eq_one_iff_inner_eq_one p.2.1).symm
  have hev_iff : ∀ᶠ p : E × (H × ℝ) in 𝓝 (a₀, (v₀, μ₀)),
      F p = F (a₀, (v₀, μ₀)) ↔ g p.1 = p.2 :=
    hF.eventually_apply_eq_iff_implicitFunctionOfProdDomain hL_inv
  have hg₀ : g a₀ = (v₀, μ₀) :=
    (hev_iff.self_of_nhds).mp rfl
  have hev_sol : ∀ᶠ a in 𝓝 a₀, F (a, g a) = F (a₀, (v₀, μ₀)) :=
    hF.eventually_apply_implicitFunctionOfProdDomain hL_inv
  let v : E → H := fun a ↦ (g a).1
  let μ : E → ℝ := fun a ↦ (g a).2
  refine ⟨v, μ, (fst ℝ H ℝ).comp g', congrArg Prod.fst hg₀, congrArg Prod.snd hg₀, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hev_sol] with a ha
    exact (hF_iff (a, g a)).mp ha
  · exact (fst ℝ H ℝ).hasStrictFDerivAt.comp a₀ hg_deriv
  · have hμ_raw : HasStrictFDerivAt μ ((snd ℝ H ℝ).comp g') a₀ :=
      (snd ℝ H ℝ).hasStrictFDerivAt.comp a₀ hg_deriv
    convert hμ_raw using 1
    rcases hsimple with ⟨hsa, hv₀, heig, _, _⟩
    have hv₀_sq : ⟪v₀, v₀⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hv₀, one_pow]
    apply ContinuousLinearMap.ext
    intro da
    simp only [comp_apply, innerSL_apply_apply, flip_apply]
    change ⟪v₀, T' da v₀⟫ = (g' da).2
    set q : H × ℝ := L.inverse (T' da v₀, 0)
    have hLq : L q = (T' da v₀, 0) := hL_inv'.self_apply_inverse (T' da v₀, 0)
    have hq₁ : (T a₀ - μ₀ • 1) q.1 - q.2 • v₀ = T' da v₀ := congrArg Prod.fst hLq
    have hinner_eq : ⟪v₀, T' da v₀⟫ = -q.2 := by
      rw [← hq₁, inner_sub_right, inner_eigenvector_sub_smul hsa heig q.1,
        inner_smul_right, hv₀_sq, mul_one, zero_sub]
    have hg'_val : (g' da).2 = -q.2 := by
      simp [g', hF'_inr, hF'_inl, q]
    rw [hg'_val, hinner_eq]
  · filter_upwards [hev_iff] with p hp hsol
    have hgp : g p.1 = p.2 := hp.mp ((hF_iff p).mpr hsol)
    exact ⟨(congrArg Prod.fst hgp).symm, (congrArg Prod.snd hgp).symm⟩

/-- **One-parameter Kato Simple Eigenvalue Perturbation Theorem.**
Specialization of `exists_hasStrictFDerivAt_simple_eigenpair` to a curve
`T : ℝ → (H →L[ℝ] H)` strictly differentiable at `t₀` with derivative `T'`. The perturbed
eigenvalue satisfies the Hellmann–Feynman derivative formula `μ'(t₀) = ⟪v₀, T' v₀⟫`. -/
theorem exists_hasStrictDerivAt_simple_eigenpair
    {T : ℝ → (H →L[ℝ] H)} {T' : H →L[ℝ] H} {t₀ μ₀ : ℝ} {v₀ : H}
    (hT : HasStrictDerivAt T T' t₀)
    (hsimple : IsSimpleSelfAdjointEigenvalue (T t₀) μ₀ v₀) :
    ∃ (v : ℝ → H) (μ : ℝ → ℝ) (v' : H),
      v t₀ = v₀ ∧
      μ t₀ = μ₀ ∧
      (∀ᶠ t in 𝓝 t₀, T t (v t) = μ t • v t ∧ ‖v t‖ = 1) ∧
      HasStrictDerivAt v v' t₀ ∧
      HasStrictDerivAt μ ⟪v₀, T' v₀⟫ t₀ ∧
      (∀ᶠ p : ℝ × (H × ℝ) in 𝓝 (t₀, (v₀, μ₀)),
        T p.1 p.2.1 = p.2.2 • p.2.1 ∧ ‖p.2.1‖ = 1 → p.2.1 = v p.1 ∧ p.2.2 = μ p.1) := by
  have hTf : HasStrictFDerivAt T (toSpanSingleton ℝ T') t₀ :=
    hasStrictDerivAt_iff_hasStrictFDerivAt.mp hT
  rcases exists_hasStrictFDerivAt_simple_eigenpair hTf hsimple with
    ⟨v, μ, v'CLM, hv₀, hμ₀, hev, hv', hμ', huniq⟩
  refine ⟨v, μ, v'CLM 1, hv₀, hμ₀, hev, hv'.hasStrictDerivAt, ?_, huniq⟩
  rw [hasStrictDerivAt_iff_hasStrictFDerivAt]
  convert hμ' using 1
  apply ContinuousLinearMap.ext
  intro r
  simp [toSpanSingleton_apply]

/-- **Square-root perturbation corollary.**
If `(μ₀, v₀)` is a strictly positive simple self-adjoint eigenpair of `T a₀` (`0 < μ₀`), then
the positive square root `σ a = √(μ a)` is strictly Fréchet differentiable at `a₀` with
derivative `(1 / (2 * √μ₀)) • ((innerSL ℝ v₀).comp (T'.flip v₀))` and satisfies `σ a ^ 2 = μ a`
near `a₀`. -/
theorem exists_hasStrictFDerivAt_simple_sqrt_eigenvalue
    {T : E → (H →L[ℝ] H)} {T' : E →L[ℝ] (H →L[ℝ] H)} {a₀ : E} {μ₀ : ℝ} {v₀ : H}
    (hT : HasStrictFDerivAt T T' a₀)
    (hsimple : IsSimpleSelfAdjointEigenvalue (T a₀) μ₀ v₀)
    (hμ₀ : 0 < μ₀) :
    ∃ (v : E → H) (μ σ : E → ℝ) (v' : E →L[ℝ] H),
      v a₀ = v₀ ∧
      μ a₀ = μ₀ ∧
      σ a₀ = Real.sqrt μ₀ ∧
      (∀ᶠ a in 𝓝 a₀, T a (v a) = μ a • v a ∧ ‖v a‖ = 1 ∧ 0 < μ a ∧ σ a ^ 2 = μ a) ∧
      HasStrictFDerivAt v v' a₀ ∧
      HasStrictFDerivAt μ ((innerSL ℝ v₀).comp (T'.flip v₀)) a₀ ∧
      HasStrictFDerivAt σ
        ((1 / (2 * Real.sqrt μ₀)) • ((innerSL ℝ v₀).comp (T'.flip v₀))) a₀ := by
  rcases exists_hasStrictFDerivAt_simple_eigenpair hT hsimple with
    ⟨v, μ, v', hv₀, hμ₀_eq, hev, hv', hμ', _⟩
  let σ : E → ℝ := fun a ↦ Real.sqrt (μ a)
  have hsqrt : HasStrictDerivAt Real.sqrt (1 / (2 * Real.sqrt μ₀)) (μ a₀) := by
    rw [hμ₀_eq]
    exact Real.hasStrictDerivAt_sqrt hμ₀.ne'
  have hσ' : HasStrictFDerivAt σ
      ((1 / (2 * Real.sqrt μ₀)) • ((innerSL ℝ v₀).comp (T'.flip v₀))) a₀ :=
    hsqrt.comp_hasStrictFDerivAt a₀ hμ'
  have hμ_pos : ∀ᶠ a in 𝓝 a₀, 0 < μ a := by
    have hcont : ContinuousAt μ a₀ := hμ'.continuousAt
    have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 (μ a₀) := by
      rw [hμ₀_eq]
      exact isOpen_Ioi.mem_nhds hμ₀
    exact hcont hmem
  refine ⟨v, μ, σ, v', hv₀, hμ₀_eq, congrArg Real.sqrt hμ₀_eq, ?_, hv', hμ', hσ'⟩
  filter_upwards [hev, hμ_pos] with a ⟨heig, hnorm⟩ hpos
  exact ⟨heig, hnorm, hpos, Real.sq_sqrt hpos.le⟩

/-- **Finite sum of simple eigenvalues corollary.**
Given a finite family of strictly differentiable operator-valued maps `T i : E → (H →L[ℝ] H)`
with simple self-adjoint eigenpairs `(μ₀ i, v₀ i)` at `a₀`, the sum of the perturbed eigenvalues
`a ↦ ∑ i, μ i a` is strictly Fréchet differentiable at `a₀` with derivative
`∑ i, (innerSL ℝ (v₀ i)).comp ((T' i).flip (v₀ i))`. -/
theorem exists_hasStrictFDerivAt_sum_simple_eigenvalues
    {ι : Type*} [Fintype ι]
    {T : ι → E → (H →L[ℝ] H)} {T' : ι → E →L[ℝ] (H →L[ℝ] H)}
    {a₀ : E} {μ₀ : ι → ℝ} {v₀ : ι → H}
    (hT : ∀ i : ι, HasStrictFDerivAt (T i) (T' i) a₀)
    (hsimple : ∀ i : ι, IsSimpleSelfAdjointEigenvalue (T i a₀) (μ₀ i) (v₀ i)) :
    ∃ (v : ι → E → H) (μ : ι → E → ℝ),
      (∀ i, v i a₀ = v₀ i ∧ μ i a₀ = μ₀ i) ∧
      (∀ i, ∀ᶠ a in 𝓝 a₀, T i a (v i a) = μ i a • v i a ∧ ‖v i a‖ = 1) ∧
      HasStrictFDerivAt (fun a ↦ ∑ i : ι, μ i a)
        (∑ i : ι, (innerSL ℝ (v₀ i)).comp ((T' i).flip (v₀ i))) a₀ := by
  have hchoice : ∀ i : ι,
      ∃ (vi : E → H) (μi : E → ℝ),
        (vi a₀ = v₀ i ∧ μi a₀ = μ₀ i) ∧
        (∀ᶠ a in 𝓝 a₀, T i a (vi a) = μi a • vi a ∧ ‖vi a‖ = 1) ∧
        HasStrictFDerivAt μi ((innerSL ℝ (v₀ i)).comp ((T' i).flip (v₀ i))) a₀ := by
    intro i
    rcases exists_hasStrictFDerivAt_simple_eigenpair (hT i) (hsimple i) with
      ⟨vi, μi, _, hvi, hμi, hev, _, hμi', _⟩
    exact ⟨vi, μi, ⟨hvi, hμi⟩, hev, hμi'⟩
  choose v μ hval hev hderiv using hchoice
  refine ⟨v, μ, hval, hev, ?_⟩
  have hsum := HasStrictFDerivAt.sum (u := (Finset.univ : Finset ι))
    (fun i _ ↦ hderiv i)
  convert hsum using 1
  ext a
  simp

end Perturbation

section Witnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def diagTwoCLM (a b : ℝ) : E2 →L[ℝ] E2 :=
  (Matrix.diagonal ![a, b]).toEuclideanLin.toContinuousLinearMap

private theorem diagTwoCLM_apply (a b : ℝ) (x : E2) (i : Fin 2) :
    diagTwoCLM a b x i = (![a, b] i) * x i := by
  simp [diagTwoCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

private theorem isSelfAdjoint_diagTwoCLM (a b : ℝ) :
    IsSelfAdjoint (diagTwoCLM a b) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  change y.ofLp 0 * (diagTwoCLM a b x 0) + y.ofLp 1 * (diagTwoCLM a b x 1) =
    (diagTwoCLM a b y 0) * x.ofLp 0 + (diagTwoCLM a b y 1) * x.ofLp 1
  simp only [diagTwoCLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem diagTwoCLM_eq_rankOne (a b : ℝ) :
    diagTwoCLM a b =
      a • (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).smulRight
            (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      b • (innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).smulRight
            (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  apply ContinuousLinearMap.ext
  intro x
  ext i
  fin_cases i
  · simp [diagTwoCLM_apply, EuclideanSpace.inner_single_left, mul_comm]
  · simp [diagTwoCLM_apply, EuclideanSpace.inner_single_left, mul_comm]

/-- **Concrete non-vacuity witness.**
For `T(t) = diag(1 + t, 2 - t)` on `EuclideanSpace ℝ (Fin 2)`, the top eigenvalue `μ₀ = 2` at
`t = 0` with unit eigenvector `e₁` is a simple self-adjoint eigenvalue, and Kato's perturbation
theorem produces a strictly differentiable eigenpair `(μ(t), v(t))` with `μ(0) = 2` and
`μ'(0) = -1`. -/
theorem simple_eigenpair_diag_two_witness :
    let T : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ (Matrix.diagonal ![1 + t, 2 - t]).toEuclideanLin.toContinuousLinearMap
    let v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    IsSimpleSelfAdjointEigenvalue (T 0) 2 v₀ ∧
      ∃ (v : ℝ → EuclideanSpace ℝ (Fin 2)) (μ : ℝ → ℝ) (v' : EuclideanSpace ℝ (Fin 2)),
        v 0 = v₀ ∧
        μ 0 = 2 ∧
        (∀ᶠ t in 𝓝 (0 : ℝ), T t (v t) = μ t • v t ∧ ‖v t‖ = 1) ∧
        HasStrictDerivAt v v' 0 ∧
        HasStrictDerivAt μ (-1) 0 := by
  intro T v₀
  have hT_eq : ∀ t : ℝ, T t = diagTwoCLM (1 + t) (2 - t) := fun _ ↦ rfl
  have hsimple : IsSimpleSelfAdjointEigenvalue (T 0) 2 v₀ := by
    apply isSimpleSelfAdjointEigenvalue_of_finiteDimensional
    · exact isSelfAdjoint_diagTwoCLM (1 + 0) (2 - 0)
    · exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1
    · ext i
      fin_cases i <;>
        simp [hT_eq, diagTwoCLM_apply, v₀]
    · intro h hh
      refine ⟨h 1, ?_⟩
      have h0 : (T 0 h) 0 = ((2 : ℝ) • h) 0 := congrArg (fun u : E2 ↦ u 0) hh
      simp only [hT_eq, diagTwoCLM_apply, Matrix.cons_val_zero, add_zero, one_mul,
        PiLp.smul_apply, smul_eq_mul] at h0
      have hh0 : h 0 = 0 := by linarith
      ext i
      fin_cases i
      · simp [v₀, hh0]
      · simp [v₀]
  refine ⟨hsimple, ?_⟩
  let P₀ : E2 →L[ℝ] E2 :=
    (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).smulRight
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  let P₁ : E2 →L[ℝ] E2 :=
    (innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).smulRight
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hT_fun : T = fun t : ℝ ↦ (1 + t) • P₀ + (2 - t) • P₁ := by
    funext t
    simpa [hT_eq, P₀, P₁] using diagTwoCLM_eq_rankOne (1 + t) (2 - t)
  have hT_deriv : HasStrictDerivAt T ((1 : ℝ) • P₀ + (-1 : ℝ) • P₁) 0 := by
    rw [hT_fun]
    have h1 : HasStrictDerivAt (fun t : ℝ ↦ (1 : ℝ) + t) 1 0 :=
      (hasStrictDerivAt_id (0 : ℝ)).const_add 1
    have h2 : HasStrictDerivAt (fun t : ℝ ↦ (2 : ℝ) - t) (-1) 0 := by
      have hsub : HasStrictDerivAt (fun t : ℝ ↦ (2 : ℝ) - t) (0 - 1) 0 :=
        (hasStrictDerivAt_const (0 : ℝ) (2 : ℝ)).sub (hasStrictDerivAt_id (0 : ℝ))
      simpa using hsub
    exact (h1.smul_const P₀).add (h2.smul_const P₁)
  rcases exists_hasStrictDerivAt_simple_eigenpair hT_deriv hsimple with
    ⟨v, μ, v', hv0, hμ0, hev, hv', hμ', _⟩
  refine ⟨v, μ, v', hv0, hμ0, hev, hv', ?_⟩
  have hval : ⟪v₀, ((1 : ℝ) • P₀ + (-1 : ℝ) • P₁) v₀⟫ = -1 := by
    simp [v₀, P₀, P₁, EuclideanSpace.inner_single_left]
  rwa [hval] at hμ'

/-- **Sharpness witness for the simplicity hypothesis.**
For `T(t) = diag(t, -t)` on `EuclideanSpace ℝ (Fin 2)`, the eigenvalue `0` at `t = 0` has
multiplicity `2` (so `IsSimpleSelfAdjointEigenvalue (T 0) 0 v₀` fails for every vector `v₀`),
the largest eigenvalue of `T(t)` is `|t|`, and `t ↦ |t|` is not differentiable at `0`. -/
theorem not_simple_and_not_differentiableAt_top_eigenvalue_diag_two :
    let T : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ (Matrix.diagonal ![t, -t]).toEuclideanLin.toContinuousLinearMap
    (∀ v₀ : EuclideanSpace ℝ (Fin 2), ¬ IsSimpleSelfAdjointEigenvalue (T 0) 0 v₀) ∧
      (∀ t : ℝ,
        (∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 ∧ T t u = |t| • u) ∧
        (∀ (μ : ℝ) (w : EuclideanSpace ℝ (Fin 2)), w ≠ 0 → T t w = μ • w → μ ≤ |t|)) ∧
      ¬ DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := by
  intro T
  have hT_eq : ∀ t : ℝ, T t = diagTwoCLM t (-t) := fun _ ↦ rfl
  refine ⟨?_, ?_, not_differentiableAt_abs_zero⟩
  · intro v₀ hsimple
    rcases hsimple with ⟨_, _, _, hker, _⟩
    have he0 : T 0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
        (0 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [hT_eq, diagTwoCLM_apply]
    have he1 : T 0 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
        (0 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [hT_eq, diagTwoCLM_apply]
    rcases hker _ he0 with ⟨c₀, hc₀⟩
    rcases hker _ he1 with ⟨c₁, hc₁⟩
    have h00 := congrArg (fun u : E2 ↦ u 0) hc₀
    have h01 := congrArg (fun u : E2 ↦ u 1) hc₀
    have h10 := congrArg (fun u : E2 ↦ u 0) hc₁
    have h11 := congrArg (fun u : E2 ↦ u 1) hc₁
    simp only [PiLp.single_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one] at h00 h01 h10 h11
    have hmul : (1 : ℝ) * 1 = (c₀ * v₀ 0) * (c₁ * v₀ 1) := by rw [← h00, ← h11]
    have hzero : (c₀ * v₀ 1) * (c₁ * v₀ 0) = 0 := by rw [← h01, ← h10]; ring
    linarith
  · intro t
    constructor
    · by_cases ht : 0 ≤ t
      · refine ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
          (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0, ?_⟩
        ext i
        fin_cases i <;>
          simp [hT_eq, diagTwoCLM_apply, abs_of_nonneg ht]
      · refine ⟨EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
          (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1, ?_⟩
        ext i
        fin_cases i <;>
          simp [hT_eq, diagTwoCLM_apply, abs_of_neg (lt_of_not_ge ht)]
    · intro μ w hw heig
      have h0 : t * w 0 = μ * w 0 := by
        simpa [hT_eq, diagTwoCLM_apply] using congrArg (fun u : E2 ↦ u 0) heig
      have h1 : (-t) * w 1 = μ * w 1 := by
        simpa [hT_eq, diagTwoCLM_apply] using congrArg (fun u : E2 ↦ u 1) heig
      by_cases hw0 : w 0 ≠ 0
      · have hμ : μ = t := mul_right_cancel₀ hw0 h0.symm
        rw [hμ]
        exact le_abs_self t
      · push Not at hw0
        have hw1 : w 1 ≠ 0 := by
          intro h1z
          apply hw
          ext i
          fin_cases i
          · exact hw0
          · exact h1z
        have hμ : μ = -t := mul_right_cancel₀ hw1 h1.symm
        rw [hμ]
        exact neg_le_abs t

end Witnesses

end ContinuousLinearMap
