module

public import PaperLib.Statistics.GaussianProcess.SequentialKriging.ConditionalGaussianFamily
public import PaperLib.Statistics.GaussianProcess.SequentialKriging.RankOneUpdate

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Analysis.Matrix.CovariancePseudoInverse
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.MeasurableSpace.Sup
import TauCeti.Probability.Distributions.Gaussian.LowDimension

/-!
# One-Step Sequential Kriging Update Operators and Conditioning

This module develops the one-step scalar kriging update operators and the one-step sequential
Gaussian process conditioning theorem on conditionally independent Gaussian process families under
standard Lean axioms:

1. **One-Step Scalar Kriging Update Operators**:
   `ProbabilityTheory.krigingUpdateMean` and `ProbabilityTheory.krigingUpdateCov`, together with
   exact algebraic bridges (`ProbabilityTheory.krigingUpdateCov_gpKrigingCov`,
   `ProbabilityTheory.krigingUpdateMean_gpKrigingMean`) to `gpKrigingMean` and `gpKrigingCov`,
   pathwise and joint continuity preservation (`ProbabilityTheory.continuous_krigingUpdateMean`,
   `ProbabilityTheory.continuous_krigingUpdateCov`), and positive-semidefinite covariance kernel
   preservation (`ProbabilityTheory.isCovarianceKernel_krigingUpdateCov`).
2. **One-Step Sequential Gaussian Conditioning**:
   `ProbabilityTheory.IsCondIndepGaussianFamily.snoc_obs` and
   `ProbabilityTheory.IsCondIndepGaussianFamily.snoc_obs_formula`, proving that adjoining a new
   observation `Y ω = f k₀ (Z ω) ω` at an `m`-measurable site `Z` produces an
   `m ⊔ MeasurableSpace.comap Y inferInstance`-conditionally independent Gaussian process family.

## Main declarations

* `ProbabilityTheory.krigingUpdateMean`, `ProbabilityTheory.krigingUpdateCov`: one-step scalar
  Schur-complement kriging mean and covariance update operators.
* `ProbabilityTheory.krigingUpdateCov_gpKrigingCov`,
  `ProbabilityTheory.krigingUpdateMean_gpKrigingMean`,
  `ProbabilityTheory.continuous_krigingUpdateMean`,
  `ProbabilityTheory.continuous_krigingUpdateCov`,
  `ProbabilityTheory.isCovarianceKernel_krigingUpdateCov`: bridges to batch kriging moments and
  preservation of continuity and covariance kernels.
* `ProbabilityTheory.IsCondIndepGaussianFamily.snoc_obs`,
  `ProbabilityTheory.IsCondIndepGaussianFamily.snoc_obs_formula`: one-step sequential conditioning
  theorem for conditionally independent Gaussian process families.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. One-step scalar kriging update operators -/

section KrigingUpdateOperators

variable {T : Type*}

/-- One-step scalar kriging conditional mean update after observing value `y : ℝ` at site `z : T`
under prior mean `μ : T → ℝ` and covariance kernel `K : T → T → ℝ`:
`μ s + (K s z / K z z) * (y - μ z)` (with `0 / 0 = 0` when `K z z = 0`). -/
@[expose] noncomputable def krigingUpdateMean (μ : T → ℝ) (K : T → T → ℝ) (z : T) (y : ℝ)
    (s : T) : ℝ :=
  μ s + (K s z / K z z) * (y - μ z)

/-- Definitional expansion of `ProbabilityTheory.krigingUpdateMean`. -/
theorem krigingUpdateMean_def (μ : T → ℝ) (K : T → T → ℝ) (z : T) (y : ℝ) :
    krigingUpdateMean μ K z y = fun s ↦ μ s + (K s z / K z z) * (y - μ z) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.krigingUpdateMean`. -/
@[simp, grind =]
theorem krigingUpdateMean_apply (μ : T → ℝ) (K : T → T → ℝ) (z : T) (y : ℝ) (s : T) :
    krigingUpdateMean μ K z y s = μ s + (K s z / K z z) * (y - μ z) := rfl

/-- One-step scalar kriging conditional covariance update after observing site `z : T` under
covariance kernel `K : T → T → ℝ`: `K s t - (K s z * K z t) / K z z` (with `0 / 0 = 0`). -/
@[expose] noncomputable def krigingUpdateCov (K : T → T → ℝ) (z : T) (s t : T) : ℝ :=
  K s t - (K s z * K z t) / K z z

/-- Definitional expansion of `ProbabilityTheory.krigingUpdateCov`. -/
theorem krigingUpdateCov_def (K : T → T → ℝ) (z : T) :
    krigingUpdateCov K z = fun s t ↦ K s t - (K s z * K z t) / K z z := rfl

/-- Pointwise evaluation of `ProbabilityTheory.krigingUpdateCov`. -/
@[simp, grind =]
theorem krigingUpdateCov_apply (K : T → T → ℝ) (z : T) (s t : T) :
    krigingUpdateCov K z s t = K s t - (K s z * K z t) / K z z := rfl

/-- Observing the prior mean `μ z` at `z` leaves the mean function unchanged. -/
theorem krigingUpdateMean_self_obs (μ : T → ℝ) (K : T → T → ℝ) (z s : T) :
    krigingUpdateMean μ K z (μ z) s = μ s := by
  simp [krigingUpdateMean_apply]

/-- When `K z z ≠ 0`, `krigingUpdateMean μ K z y` interpolates the observed value `y` at `z`. -/
theorem krigingUpdateMean_at_obs (μ : T → ℝ) (K : T → T → ℝ) {z : T} (hz : K z z ≠ 0) (y : ℝ) :
    krigingUpdateMean μ K z y z = y := by
  rw [krigingUpdateMean_apply, div_self hz, one_mul, add_sub_cancel]

/-- Bridge between `krigingUpdateCov` and `gpKrigingCov` under `Fin.snoc`. -/
theorem krigingUpdateCov_gpKrigingCov {n : ℕ} {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (x : Fin n → T) (z s t : T) :
    krigingUpdateCov (gpKrigingCov K x) z s t = gpKrigingCov K (Fin.snoc x z) s t := by
  rw [krigingUpdateCov_apply, gpKrigingCov_snoc hK x z s t]

/-- Bridge between `krigingUpdateMean` and `gpKrigingMean` under `Fin.snoc` when zero conditional
variance at `z` implies `y_new = gpKrigingMean m K x y z`. -/
theorem krigingUpdateMean_gpKrigingMean {n : ℕ} (m : T → ℝ) {K : T → T → ℝ}
    (hK : IsCovarianceKernel K) (x : Fin n → T) (z : T) (y : Fin n → ℝ) (y_new : ℝ)
    (hcons : gpKrigingCov K x z z = 0 → y_new = gpKrigingMean m K x y z) (s : T) :
    krigingUpdateMean (gpKrigingMean m K x y) (gpKrigingCov K x) z y_new s =
      gpKrigingMean m K (Fin.snoc x z) (Fin.snoc y y_new) s := by
  rw [krigingUpdateMean_apply, gpKrigingMean_snoc_of_eq m hK x z y y_new hcons s]

private lemma krigingUpdateCov_eq_gpKrigingCov_snoc_elim0 {K : T → T → ℝ}
    (hK : IsCovarianceKernel K) (z s t : T) :
    krigingUpdateCov K z s t = gpKrigingCov K (Fin.snoc (Fin.elim0 : Fin 0 → T) z) s t := by
  rw [← krigingUpdateCov_gpKrigingCov hK Fin.elim0 z s t]
  congr 1
  ext a b
  exact (gpKrigingCov_isEmpty K _ a b).symm

/-- Symmetry of `krigingUpdateCov K z` for any covariance kernel `K`. -/
theorem krigingUpdateCov_symm {K : T → T → ℝ} (hK : IsCovarianceKernel K) (z s t : T) :
    krigingUpdateCov K z s t = krigingUpdateCov K z t s := by
  rw [krigingUpdateCov_eq_gpKrigingCov_snoc_elim0 hK z s t,
    krigingUpdateCov_eq_gpKrigingCov_snoc_elim0 hK z t s]
  exact gpKrigingCov_symm hK _ s t

/-- Nonnegativity of the diagonal variance `krigingUpdateCov K z s s` for a covariance kernel `K`.
-/
theorem krigingUpdateCov_diag_nonneg {K : T → T → ℝ} (hK : IsCovarianceKernel K) (z s : T) :
    0 ≤ krigingUpdateCov K z s s := by
  rw [krigingUpdateCov_eq_gpKrigingCov_snoc_elim0 hK z s s]
  exact gpKrigingCov_nonneg hK _ s

/-- Variance reduction `krigingUpdateCov K z s s ≤ K s s` for a covariance kernel `K`. -/
theorem krigingUpdateCov_diag_le {K : T → T → ℝ} (hK : IsCovarianceKernel K) (z s : T) :
    krigingUpdateCov K z s s ≤ K s s := by
  rw [krigingUpdateCov_eq_gpKrigingCov_snoc_elim0 hK z s s]
  exact gpKrigingCov_le_prior hK _ s

/-- Vanishing of `krigingUpdateCov K z z t` at the observed site `z` on the left. -/
theorem krigingUpdateCov_at_obs_left {K : T → T → ℝ} (hK : IsCovarianceKernel K) (z t : T) :
    krigingUpdateCov K z z t = 0 := by
  rw [krigingUpdateCov_eq_gpKrigingCov_snoc_elim0 hK z z t]
  exact gpKrigingCov_eq_zero_of_mem hK _ ⟨Fin.last 0, Fin.snoc_last _ _⟩

/-- Vanishing of `krigingUpdateCov K z s z` at the observed site `z` on the right. -/
theorem krigingUpdateCov_at_obs_right {K : T → T → ℝ} (hK : IsCovarianceKernel K) (z s : T) :
    krigingUpdateCov K z s z = 0 := by
  rw [krigingUpdateCov_eq_gpKrigingCov_snoc_elim0 hK z s z]
  exact gpKrigingCov_eq_zero_of_mem_right hK _ ⟨Fin.last 0, Fin.snoc_last _ _⟩

/-- Continuity preservation for `krigingUpdateMean`: if `μ` and `Function.uncurry K` are
continuous, then `krigingUpdateMean μ K z y` is continuous. -/
theorem continuous_krigingUpdateMean [TopologicalSpace T] {μ : T → ℝ} (hμ : Continuous μ)
    {K : T → T → ℝ} (hK : Continuous (Function.uncurry K)) (z : T) (y : ℝ) :
    Continuous (krigingUpdateMean μ K z y) := by
  rw [krigingUpdateMean_def]
  have hKz : Continuous (fun s : T ↦ K s z) :=
    hK.comp (continuous_id.prodMk continuous_const)
  exact hμ.add ((hKz.div_const (K z z)).mul continuous_const)

/-- Joint continuity preservation for `krigingUpdateCov`: if `Function.uncurry K` is continuous,
then `Function.uncurry (krigingUpdateCov K z)` is continuous. -/
theorem continuous_krigingUpdateCov [TopologicalSpace T] {K : T → T → ℝ}
    (hK : Continuous (Function.uncurry K)) (z : T) :
    Continuous (Function.uncurry (krigingUpdateCov K z)) := by
  have heq : Function.uncurry (krigingUpdateCov K z) =
      fun p : T × T ↦ K p.1 p.2 - (K p.1 z * K z p.2) / K z z := by
    ext ⟨s, t⟩
    exact krigingUpdateCov_apply K z s t
  rw [heq]
  have hK1 : Continuous (fun p : T × T ↦ K p.1 z) :=
    hK.comp (continuous_fst.prodMk continuous_const)
  have hK2 : Continuous (fun p : T × T ↦ K z p.2) :=
    hK.comp (continuous_const.prodMk continuous_snd)
  exact hK.sub ((hK1.mul hK2).div_const (K z z))

/-- Covariance-kernel preservation for `krigingUpdateCov`: if `K` is a covariance kernel, then
`krigingUpdateCov K z` is a covariance kernel. -/
theorem isCovarianceKernel_krigingUpdateCov {K : T → T → ℝ} (hK : IsCovarianceKernel K) (z : T) :
    IsCovarianceKernel (krigingUpdateCov K z) := by
  have heq : krigingUpdateCov K z = gpKrigingCov K (Fin.snoc (Fin.elim0 : Fin 0 → T) z) := by
    ext s t
    exact krigingUpdateCov_eq_gpKrigingCov_snoc_elim0 hK z s t
  rw [heq]
  exact isCovarianceKernel_gpKrigingCov hK _

end KrigingUpdateOperators

/-! ### 2. One-step sequential conditioning for Gaussian process families -/

section SnocObs

private abbrev StepIdx {α : Type*} (n : α → ℕ) := (Σ k : α, Fin (n k)) ⊕ Unit

private abbrev StepBlockIdx {α : Type*} (n : α → ℕ) (k₀ : α) (k : α) :=
  Fin (n k) ⊕ PLift (k = k₀)

private def stepIndexEquiv {α : Type*} (n : α → ℕ) (k₀ : α) :
    (Σ k : α, StepBlockIdx n k₀ k) ≃ StepIdx n where
  toFun
    | ⟨k, Sum.inl a⟩ => Sum.inl ⟨k, a⟩
    | ⟨_, Sum.inr _⟩ => Sum.inr ()
  invFun
    | Sum.inl ⟨k, a⟩ => ⟨k, Sum.inl a⟩
    | Sum.inr () => ⟨k₀, Sum.inr ⟨rfl⟩⟩
  left_inv
    | ⟨_, Sum.inl _⟩ => rfl
    | ⟨_, Sum.inr ⟨hk⟩⟩ => by subst hk; rfl
  right_inv
    | Sum.inl ⟨_, _⟩ => rfl
    | Sum.inr () => rfl

@[simp]
private lemma stepIndexEquiv_inl {α : Type*} (n : α → ℕ) (k₀ k : α) (a : Fin (n k)) :
    stepIndexEquiv n k₀ ⟨k, Sum.inl a⟩ = Sum.inl ⟨k, a⟩ := rfl

@[simp]
private lemma stepIndexEquiv_inr {α : Type*} (n : α → ℕ) (k₀ k : α) (hk : PLift (k = k₀)) :
    stepIndexEquiv n k₀ ⟨k, Sum.inr hk⟩ = Sum.inr () := rfl

private def stepBlockSite {α Ω : Type*} {T : α → Type*}
    (k₀ : α) (Z : Ω → T k₀) (n : α → ℕ) (u : ∀ k, Fin (n k) → T k) (ω : Ω) (k : α) :
    StepBlockIdx n k₀ k → T k :=
  Sum.elim (u k) (fun hk ↦ hk.down ▸ Z ω)

private def stepBlockMean {α Ω : Type*} {T : α → Type*}
    (μ_cond : ∀ k : α, Ω → T k → ℝ) (k₀ : α) (Z : Ω → T k₀)
    (n : α → ℕ) (u : ∀ k, Fin (n k) → T k) (ω : Ω) (k : α) :
    StepBlockIdx n k₀ k → ℝ :=
  Sum.elim (fun a ↦ μ_cond k ω (u k a)) (fun _ ↦ μ_cond k₀ ω (Z ω))

private def stepBlockCov {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (K_cond : ∀ k : α, Ω → T k → T k → ℝ) (k₀ : α) (Z : Ω → T k₀)
    (n : α → ℕ) (u : ∀ k, Fin (n k) → T k) (ω : Ω) :
    Matrix (Σ k : α, StepBlockIdx n k₀ k) (Σ k : α, StepBlockIdx n k₀ k) ℝ :=
  Matrix.of fun p q ↦
    if hkk : p.1 = q.1 then
      K_cond p.1 ω (stepBlockSite k₀ Z n u ω p.1 p.2)
        (stepBlockSite k₀ Z n u ω p.1 (hkk ▸ q.2))
    else 0

private noncomputable def stepJointMean {α Ω : Type*} {T : α → Type*}
    (μ_cond : ∀ k : α, Ω → T k → ℝ) (k₀ : α) (Z : Ω → T k₀)
    (n : α → ℕ) (u : ∀ k, Fin (n k) → T k) (ω : Ω) :
    EuclideanSpace ℝ (StepIdx n) :=
  WithLp.toLp 2 (Sum.elim (fun p ↦ μ_cond p.1 ω (u p.1 p.2)) (fun _ ↦ μ_cond k₀ ω (Z ω)))

private def stepJointCov {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (K_cond : ∀ k : α, Ω → T k → T k → ℝ) (k₀ : α) (Z : Ω → T k₀)
    (n : α → ℕ) (u : ∀ k, Fin (n k) → T k) (ω : Ω) :
    Matrix (StepIdx n) (StepIdx n) ℝ :=
  Matrix.of fun x y ↦ match x, y with
    | Sum.inl ⟨k₁, a⟩, Sum.inl ⟨k₂, b⟩ =>
      if hkk : k₁ = k₂ then K_cond k₁ ω (u k₁ a) (u k₁ (hkk ▸ b)) else 0
    | Sum.inl ⟨k₁, a⟩, Sum.inr _ =>
      if hk : k₁ = k₀ then K_cond k₀ ω (u k₀ (hk ▸ a)) (Z ω) else 0
    | Sum.inr _, Sum.inl ⟨k₂, b⟩ =>
      if hk : k₂ = k₀ then K_cond k₀ ω (Z ω) (u k₀ (hk ▸ b)) else 0
    | Sum.inr _, Sum.inr _ => K_cond k₀ ω (Z ω) (Z ω)

private lemma stepJointCov_eq_submatrix {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (K_cond : ∀ k : α, Ω → T k → T k → ℝ) (k₀ : α) (Z : Ω → T k₀)
    (n : α → ℕ) (u : ∀ k, Fin (n k) → T k) (ω : Ω) :
    stepJointCov K_cond k₀ Z n u ω =
      (stepBlockCov K_cond k₀ Z n u ω).submatrix
        (stepIndexEquiv n k₀).symm (stepIndexEquiv n k₀).symm := by
  ext x y
  rcases x with ⟨k₁, a⟩ | ⟨⟩ <;> rcases y with ⟨k₂, b⟩ | ⟨⟩
  · by_cases hkk : k₁ = k₂
    · subst hkk
      simp [stepJointCov, stepBlockCov, stepIndexEquiv, stepBlockSite]
    · simp [stepJointCov, stepBlockCov, stepIndexEquiv, hkk]
  · by_cases hk : k₁ = k₀
    · subst hk
      simp [stepJointCov, stepBlockCov, stepIndexEquiv, stepBlockSite]
    · simp [stepJointCov, stepBlockCov, stepIndexEquiv, hk]
  · by_cases hk : k₂ = k₀
    · subst hk
      simp [stepJointCov, stepBlockCov, stepIndexEquiv, stepBlockSite]
    · have hk' : k₀ ≠ k₂ := Ne.symm hk
      simp [stepJointCov, stepBlockCov, stepIndexEquiv, hk, hk']
  · simp [stepJointCov, stepBlockCov, stepIndexEquiv, stepBlockSite]

private lemma stepBlockCov_posSemidef {α Ω : Type*} [Finite α] [DecidableEq α] {T : α → Type*}
    {K_cond : ∀ k : α, Ω → T k → T k → ℝ} (ω : Ω)
    (hK : ∀ k, IsCovarianceKernel (K_cond k ω))
    (k₀ : α) (Z : Ω → T k₀) (n : α → ℕ) (u : ∀ k, Fin (n k) → T k) :
    (stepBlockCov K_cond k₀ Z n u ω).PosSemidef := by
  let _ : Fintype α := Fintype.ofFinite α
  have hsymm : (stepBlockCov K_cond k₀ Z n u ω).IsHermitian := by
    ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
    simp only [stepBlockCov, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    by_cases hkk : k₂ = k₁
    · subst hkk
      simp [(hK k₂).symm]
    · have hkk' : k₁ ≠ k₂ := Ne.symm hkk
      simp [hkk, hkk']
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun x ↦ ?_⟩
  have hquad : star x ⬝ᵥ (stepBlockCov K_cond k₀ Z n u ω *ᵥ x) =
      ∑ k : α, (fun i ↦ x ⟨k, i⟩) ⬝ᵥ
        (kernelGramMatrix (K_cond k ω) (stepBlockSite k₀ Z n u ω k) *ᵥ fun j ↦ x ⟨k, j⟩) := by
    simp only [stepBlockCov, dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial,
      Finset.mul_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp [kernelGramMatrix_apply]
    · intro k' _ hk'
      exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hk']
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hquad]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hpsd := (hK k).posSemidef_kernelGramMatrix (stepBlockSite k₀ Z n u ω k)
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (fun i ↦ x ⟨k, i⟩)

private lemma stepJointCov_posSemidef {α Ω : Type*} [Finite α] [DecidableEq α] {T : α → Type*}
    {K_cond : ∀ k : α, Ω → T k → T k → ℝ} (ω : Ω)
    (hK : ∀ k, IsCovarianceKernel (K_cond k ω))
    (k₀ : α) (Z : Ω → T k₀) (n : α → ℕ) (u : ∀ k, Fin (n k) → T k) :
    (stepJointCov K_cond k₀ Z n u ω).PosSemidef := by
  rw [stepJointCov_eq_submatrix]
  exact (stepBlockCov_posSemidef ω hK k₀ Z n u).submatrix _

private lemma stepJointCharFun_eq {α Ω : Type*} [Fintype α] [DecidableEq α] {T : α → Type*}
    {μ_cond : ∀ k : α, Ω → T k → ℝ} {K_cond : ∀ k : α, Ω → T k → T k → ℝ}
    (ω : Ω) (hK : ∀ k, IsCovarianceKernel (K_cond k ω))
    (k₀ : α) (Z : Ω → T k₀) (n : α → ℕ) (u : ∀ k, Fin (n k) → T k)
    (ξ : EuclideanSpace ℝ (StepIdx n)) :
    charFun (multivariateGaussian (stepJointMean μ_cond k₀ Z n u ω)
        (stepJointCov K_cond k₀ Z n u ω)) ξ =
      (∏ k : α, if k = k₀ then 1 else Complex.exp
        ((∑ a, ξ (Sum.inl ⟨k, a⟩) * μ_cond k ω (u k a) : ℝ) * Complex.I -
          ((∑ a, ∑ b, ξ (Sum.inl ⟨k, a⟩) * K_cond k ω (u k a) (u k b) *
            ξ (Sum.inl ⟨k, b⟩) : ℝ) : ℂ) / 2)) *
      Complex.exp
        (((∑ a, ξ (Sum.inl ⟨k₀, a⟩) * μ_cond k₀ ω (u k₀ a)) +
          ξ (Sum.inr ()) * μ_cond k₀ ω (Z ω) : ℝ) * Complex.I -
          (((∑ a, ∑ b, ξ (Sum.inl ⟨k₀, a⟩) * K_cond k₀ ω (u k₀ a) (u k₀ b) *
              ξ (Sum.inl ⟨k₀, b⟩)) +
            2 * ∑ a, ξ (Sum.inl ⟨k₀, a⟩) * K_cond k₀ ω (u k₀ a) (Z ω) * ξ (Sum.inr ()) +
            ξ (Sum.inr ()) * K_cond k₀ ω (Z ω) (Z ω) * ξ (Sum.inr ()) : ℝ) : ℂ) / 2) := by
  let θ (k : α) (a : Fin (n k)) : ℝ := ξ (Sum.inl ⟨k, a⟩)
  let η : ℝ := ξ (Sum.inr ())
  let ξ' : (Σ k : α, StepBlockIdx n k₀ k) → ℝ := fun p ↦ ξ (stepIndexEquiv n k₀ p)
  have hpsd := stepJointCov_posSemidef ω hK k₀ Z n u
  rw [charFun_multivariateGaussian hpsd ξ]
  have h1 : (∏ k : α, if k = k₀ then (1 : ℂ) else Complex.exp
      ((∑ a, θ k a * μ_cond k ω (u k a) : ℝ) * Complex.I -
        ((∑ a, ∑ b, θ k a * K_cond k ω (u k a) (u k b) * θ k b : ℝ) : ℂ) / 2)) =
      Complex.exp (∑ k ∈ Finset.univ.erase k₀,
        ((∑ a, θ k a * μ_cond k ω (u k a) : ℝ) * Complex.I -
          ((∑ a, ∑ b, θ k a * K_cond k ω (u k a) (u k b) * θ k b : ℝ) : ℂ) / 2)) := by
    have hite := (Finset.prod_erase_mul Finset.univ
      (fun k ↦ if k = k₀ then (1 : ℂ) else Complex.exp
        ((∑ a, θ k a * μ_cond k ω (u k a) : ℝ) * Complex.I -
          ((∑ a, ∑ b, θ k a * K_cond k ω (u k a) (u k b) * θ k b : ℝ) : ℂ) / 2))
      (Finset.mem_univ k₀)).symm
    simp only [↓reduceIte, mul_one] at hite
    rw [hite, Complex.exp_sum]
    exact Finset.prod_congr rfl fun k hk ↦
      ite_eq_right_iff.mpr fun hk0 ↦ absurd hk0 (Finset.ne_of_mem_erase hk)
  rw [h1, ← Complex.exp_add]
  congr 1
  have huniv0 : (Finset.univ : Finset (PLift (k₀ = k₀))) = {PLift.up rfl} := by
    ext ⟨h'⟩; simp
  have hmean_re : ⟪ξ, stepJointMean μ_cond k₀ Z n u ω⟫ =
      ∑ k : α, ∑ i : StepBlockIdx n k₀ k, ξ' ⟨k, i⟩ * stepBlockMean μ_cond k₀ Z n u ω k i := by
    have hre := (Equiv.sum_comp (stepIndexEquiv n k₀)
      (fun x : StepIdx n ↦ (stepJointMean μ_cond k₀ Z n u ω).ofLp x * ξ x)).symm
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [hre, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rcases i with a | hk
    · simp [ξ', stepJointMean, stepBlockMean, mul_comm]
    · simp [ξ', stepJointMean, stepBlockMean, mul_comm]
  have hm_eq : ⟪ξ, stepJointMean μ_cond k₀ Z n u ω⟫ =
      (∑ k ∈ Finset.univ.erase k₀, ∑ a, θ k a * μ_cond k ω (u k a)) +
        ((∑ a, θ k₀ a * μ_cond k₀ ω (u k₀ a)) + η * μ_cond k₀ ω (Z ω)) := by
    rw [hmean_re, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hempty : IsEmpty (PLift (k = k₀)) :=
        ⟨fun h' ↦ Finset.ne_of_mem_erase hk h'.down⟩
      simp [StepBlockIdx, Fintype.sum_sum_type, stepBlockMean, ξ', θ]
    · simp [StepBlockIdx, Fintype.sum_sum_type, stepBlockMean, ξ', huniv0, θ, η]
  have hcov_re : ξ.ofLp ⬝ᵥ (stepJointCov K_cond k₀ Z n u ω *ᵥ ξ.ofLp) =
      ∑ k : α, ∑ i : StepBlockIdx n k₀ k, ∑ j : StepBlockIdx n k₀ k,
        ξ' ⟨k, i⟩ * K_cond k ω (stepBlockSite k₀ Z n u ω k i)
          (stepBlockSite k₀ Z n u ω k j) * ξ' ⟨k, j⟩ := by
    rw [stepJointCov_eq_submatrix]
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Finset.mul_sum]
    rw [← Equiv.sum_comp (stepIndexEquiv n k₀)]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp (stepIndexEquiv n k₀)]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sigma, stepBlockCov, Matrix.of_apply]
    rw [Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun j _ ↦ by simp [ξ', mul_assoc]
    · intro k' _ hk'
      exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hk']
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hS_eq : ξ.ofLp ⬝ᵥ (stepJointCov K_cond k₀ Z n u ω *ᵥ ξ.ofLp) =
      (∑ k ∈ Finset.univ.erase k₀, ∑ a, ∑ b, θ k a * K_cond k ω (u k a) (u k b) * θ k b) +
        ((∑ a, ∑ b, θ k₀ a * K_cond k₀ ω (u k₀ a) (u k₀ b) * θ k₀ b) +
          2 * ∑ a, θ k₀ a * K_cond k₀ ω (u k₀ a) (Z ω) * η +
          η * K_cond k₀ ω (Z ω) (Z ω) * η) := by
    rw [hcov_re, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hempty : IsEmpty (PLift (k = k₀)) :=
        ⟨fun h' ↦ Finset.ne_of_mem_erase hk h'.down⟩
      simp [StepBlockIdx, Fintype.sum_sum_type, stepBlockSite, ξ', θ]
    · simp only [StepBlockIdx, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, huniv0,
        Finset.sum_singleton, Finset.sum_add_distrib, stepBlockSite, ξ', stepIndexEquiv_inl,
        stepIndexEquiv_inr, two_mul]
      have hsym : ∑ b : Fin (n k₀), η * K_cond k₀ ω (Z ω) (u k₀ b) * θ k₀ b =
          ∑ a : Fin (n k₀), θ k₀ a * K_cond k₀ ω (u k₀ a) (Z ω) * η := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [(hK k₀).symm (Z ω) (u k₀ a)]
        dsimp only [θ, η]; ring
      dsimp only [θ, η] at hsym ⊢
      linarith
  rw [hm_eq, hS_eq, Finset.sum_sub_distrib, ← Finset.sum_div]
  dsimp only [θ, η]
  simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Finset.sum_mul, add_mul]
  ring

private noncomputable def stepJointKernel {α Ω : Type*} [Fintype α] [DecidableEq α]
    {T : α → Type*} {m : MeasurableSpace Ω}
    (μ_cond : ∀ k : α, Ω → T k → ℝ) (K_cond : ∀ k : α, Ω → T k → T k → ℝ)
    (k₀ : α) (Z : Ω → T k₀) (n : α → ℕ) (u : ∀ k, Fin (n k) → T k)
    (hμ_meas : ∀ k t, Measurable[m] (fun ω ↦ μ_cond k ω t))
    (hK_meas : ∀ k s t, Measurable[m] (fun ω ↦ K_cond k ω s t))
    (hμZ_m : Measurable[m] (fun ω ↦ μ_cond k₀ ω (Z ω)))
    (hKZ_m : Measurable[m] (fun ω ↦ K_cond k₀ ω (Z ω) (Z ω)))
    (hK1_m : ∀ s : T k₀, Measurable[m] (fun ω ↦ K_cond k₀ ω s (Z ω)))
    (hK2_m : ∀ t : T k₀, Measurable[m] (fun ω ↦ K_cond k₀ ω (Z ω) t)) :
    @Kernel Ω (EuclideanSpace ℝ (StepIdx n)) m _ where
  toFun ω :=
    multivariateGaussian (stepJointMean μ_cond k₀ Z n u ω) (stepJointCov K_cond k₀ Z n u ω)
  measurable' := by
    have hμV : Measurable[m] (stepJointMean μ_cond k₀ Z n u) := by
      refine (PiLp.continuous_toLp (p := 2) (β := fun _ : StepIdx n ↦ ℝ)).measurable.comp ?_
      refine measurable_pi_iff.mpr fun x ↦ ?_
      rcases x with ⟨k, a⟩ | ⟨⟩
      · exact hμ_meas k (u k a)
      · exact hμZ_m
    have hSV : Measurable[m] (stepJointCov K_cond k₀ Z n u) := by
      refine Measurable.of_eval_matrix (stepJointCov K_cond k₀ Z n u) fun x y ↦ ?_
      rcases x with ⟨k₁, a⟩ | ⟨⟩ <;> rcases y with ⟨k₂, b⟩ | ⟨⟩
      · by_cases hkk : k₁ = k₂
        · subst hkk
          simpa [stepJointCov] using hK_meas k₁ (u k₁ a) (u k₁ b)
        · simp [stepJointCov, hkk]
      · by_cases hk : k₁ = k₀
        · subst hk
          simpa [stepJointCov] using hK1_m (u k₁ a)
        · simp [stepJointCov, hk]
      · by_cases hk : k₂ = k₀
        · subst hk
          simpa [stepJointCov] using hK2_m (u k₂ b)
        · simp [stepJointCov, hk]
      · simpa [stepJointCov] using hKZ_m
    exact measurable_multivariateGaussian.comp (hμV.prodMk hSV)

private lemma stepCondKernel_integral_eq {α Ω : Type*} [Fintype α] [DecidableEq α]
    {T : α → Type*} {μ_cond : ∀ k : α, Ω → T k → ℝ} {K_cond : ∀ k : α, Ω → T k → T k → ℝ}
    (ω : Ω) (hK : ∀ k, IsCovarianceKernel (K_cond k ω))
    (k₀ : α) (Z : Ω → T k₀) (n : α → ℕ) (u : ∀ k, Fin (n k) → T k)
    (θ : ∀ k, Fin (n k) → ℝ) {B : Set ℝ} [DecidablePred (· ∈ B)] (hB : MeasurableSet B) :
    ∫ x : EuclideanSpace ℝ (StepIdx n),
      (if x (Sum.inr ()) ∈ B then
        Complex.exp ((∑ k, ∑ a, θ k a * x (Sum.inl ⟨k, a⟩) : ℝ) * Complex.I)
      else 0)
      ∂(multivariateGaussian (stepJointMean μ_cond k₀ Z n u ω)
        (stepJointCov K_cond k₀ Z n u ω)) =
    ∫ y in B,
      ((∏ k ∈ Finset.univ.erase k₀, Complex.exp
        ((∑ a, θ k a * μ_cond k ω (u k a) : ℝ) * Complex.I -
          ((∑ a, ∑ b, θ k a * K_cond k ω (u k a) (u k b) * θ k b : ℝ) : ℂ) / 2)) *
      Complex.exp
        (((∑ a, θ k₀ a * (μ_cond k₀ ω (u k₀ a) -
            (K_cond k₀ ω (u k₀ a) (Z ω) / K_cond k₀ ω (Z ω) (Z ω)) *
              μ_cond k₀ ω (Z ω))) : ℝ) * Complex.I -
          ((∑ a, ∑ b, θ k₀ a *
            krigingUpdateCov (K_cond k₀ ω) (Z ω) (u k₀ a) (u k₀ b) * θ k₀ b : ℝ) : ℂ) / 2)) *
      Complex.exp (((∑ a : Fin (n k₀), θ k₀ a *
        (K_cond k₀ ω (u k₀ a) (Z ω) / K_cond k₀ ω (Z ω) (Z ω))) * y : ℝ) * Complex.I)
      ∂(gaussianReal (μ_cond k₀ ω (Z ω)) (K_cond k₀ ω (Z ω) (Z ω)).toNNReal) := by
  classical
  let μ_V := stepJointMean μ_cond k₀ Z n u ω
  let S_V := stepJointCov K_cond k₀ Z n u ω
  have hS_psd : S_V.PosSemidef := stepJointCov_posSemidef ω hK k₀ Z n u
  have hS22_psd : (S_V.submatrix Sum.inr Sum.inr).PosSemidef :=
    hS_psd.submatrix Sum.inr
  let g₁ (x : EuclideanSpace ℝ (StepIdx n)) : ℂ :=
    if x (Sum.inr ()) ∈ B then
      Complex.exp ((∑ k, ∑ a, θ k a * x (Sum.inl ⟨k, a⟩) : ℝ) * Complex.I)
    else 0
  let g₂ (p : EuclideanSpace ℝ Unit × EuclideanSpace ℝ (Σ k : α, Fin (n k))) : ℂ :=
    if p.1 () ∈ B then
      Complex.exp ((∑ k, ∑ a, θ k a * p.2 ⟨k, a⟩ : ℝ) * Complex.I)
    else 0
  have h_pair_meas : Measurable (fun x : EuclideanSpace ℝ (StepIdx n) ↦
      ((EuclideanSpace.sumEquivProd x).2, (EuclideanSpace.sumEquivProd x).1)) := by
    fun_prop
  have hg₂_eq (x : EuclideanSpace ℝ (StepIdx n)) :
      g₁ x = g₂ ((EuclideanSpace.sumEquivProd x).2, (EuclideanSpace.sumEquivProd x).1) := by
    simp [g₁, g₂]
  have hg₂_meas : Measurable g₂ := by
    have hB2 : MeasurableSet
        {p : EuclideanSpace ℝ Unit × EuclideanSpace ℝ (Σ k : α, Fin (n k)) | p.1 () ∈ B} :=
      hB.preimage ((EuclideanSpace.proj (ι := Unit) ()).continuous.measurable.comp
        continuous_fst.measurable)
    refine Measurable.ite hB2 ?_ measurable_const
    refine (Continuous.measurable (by fun_prop : Continuous fun r : ℝ ↦
      Complex.exp ((r : ℝ) * Complex.I))).comp ?_
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      Finset.measurable_sum Finset.univ fun a _ ↦
        ((EuclideanSpace.proj (ι := Σ k : α, Fin (n k)) ⟨k, a⟩).continuous.measurable.comp
          continuous_snd.measurable).const_mul (θ k a)
  let μ_obs := multivariateGaussian (EuclideanSpace.sumEquivProd μ_V).2
    (S_V.submatrix Sum.inr Sum.inr)
  have hcond_law : (multivariateGaussian μ_V S_V).map (fun x ↦
      ((EuclideanSpace.sumEquivProd x).2, (EuclideanSpace.sumEquivProd x).1)) =
      μ_obs ⊗ₘ μ_V.gaussianCondKernel S_V :=
    EuclideanSpace.map_snd_fst_multivariateGaussian μ_V hS_psd
  have hg₂_int : Integrable g₂ (μ_obs ⊗ₘ μ_V.gaussianCondKernel S_V) :=
    Integrable.of_bound hg₂_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ by
      dsimp [g₂]
      split_ifs
      · exact (Complex.norm_exp_ofReal_mul_I _).le
      · simp)
  have h_map : ∫ x, g₁ x ∂(multivariateGaussian μ_V S_V) =
      ∫ y_vec : EuclideanSpace ℝ Unit,
        ∫ x₁ : EuclideanSpace ℝ (Σ k : α, Fin (n k)),
          g₂ (y_vec, x₁) ∂(μ_V.gaussianCondKernel S_V y_vec) ∂μ_obs := by
    simp_rw [hg₂_eq]
    rw [← integral_map h_pair_meas.aemeasurable hg₂_meas.aestronglyMeasurable, hcond_law,
      Measure.integral_compProd hg₂_int]
  have hμ_obs_eq : μ_obs =
      (gaussianReal (μ_cond k₀ ω (Z ω)) (K_cond k₀ ω (Z ω) (Z ω)).toNNReal).map
        (EuclideanSpace.single ()) := by
    dsimp [μ_obs]
    rw [EuclideanSpace.multivariateGaussian_eq_map_single]
    simp [μ_V, S_V, stepJointMean, stepJointCov]
  let φ_m : ℂ :=
    (∏ k ∈ Finset.univ.erase k₀, Complex.exp
      ((∑ a, θ k a * μ_cond k ω (u k a) : ℝ) * Complex.I -
        ((∑ a, ∑ b, θ k a * K_cond k ω (u k a) (u k b) * θ k b : ℝ) : ℂ) / 2)) *
    Complex.exp
      (((∑ a, θ k₀ a * (μ_cond k₀ ω (u k₀ a) -
          (K_cond k₀ ω (u k₀ a) (Z ω) / K_cond k₀ ω (Z ω) (Z ω)) *
            μ_cond k₀ ω (Z ω))) : ℝ) * Complex.I -
        ((∑ a, ∑ b, θ k₀ a *
          krigingUpdateCov (K_cond k₀ ω) (Z ω) (u k₀ a) (u k₀ b) * θ k₀ b : ℝ) : ℂ) / 2)
  let γ : ℝ :=
    ∑ a : Fin (n k₀), θ k₀ a * (K_cond k₀ ω (u k₀ a) (Z ω) / K_cond k₀ ω (Z ω) (Z ω))
  let F_y (y : ℝ) : ℂ := if y ∈ B then φ_m * Complex.exp ((γ * y : ℝ) * Complex.I) else 0
  have hF_y_meas : Measurable F_y :=
    Measurable.ite hB (measurable_const.mul (Continuous.measurable (by fun_prop :
      Continuous fun y : ℝ ↦ Complex.exp ((γ * y : ℝ) * Complex.I)))) measurable_const
  have hinner_eval (y_vec : EuclideanSpace ℝ Unit) :
      (∫ x₁, g₂ (y_vec, x₁) ∂(μ_V.gaussianCondKernel S_V y_vec)) = F_y (y_vec ()) := by
    by_cases hy : y_vec () ∈ B
    · simp only [g₂, F_y, hy, ↓reduceIte, EuclideanSpace.gaussianCondKernel_apply]
      let θ_tot : EuclideanSpace ℝ (Σ k : α, Fin (n k)) :=
        WithLp.toLp 2 fun p ↦ θ p.1 p.2
      have hin2 (x₁ : EuclideanSpace ℝ (Σ k : α, Fin (n k))) :
          Complex.exp ((∑ k, ∑ a, θ k a * x₁ ⟨k, a⟩ : ℝ) * Complex.I) =
            Complex.exp (⟪x₁, θ_tot⟫ * Complex.I) := by
        congr 2; simp [θ_tot, PiLp.inner_apply, Fintype.sum_sigma]
      simp_rw [hin2]
      rw [← charFun_apply, charFun_multivariateGaussian hS_psd.gaussianCondCov θ_tot]
      have hrem : (∏ k ∈ Finset.univ.erase k₀, Complex.exp
          ((∑ a, θ k a * (μ_V.gaussianCondMean S_V y_vec) ⟨k, a⟩ : ℝ) * Complex.I -
            ((∑ a, ∑ b, θ k a * S_V.gaussianCondCov ⟨k, a⟩ ⟨k, b⟩ * θ k b : ℝ) : ℂ) / 2)) =
          (∏ k ∈ Finset.univ.erase k₀, Complex.exp
            ((∑ a, θ k a * μ_cond k ω (u k a) : ℝ) * Complex.I -
              ((∑ a, ∑ b, θ k a * K_cond k ω (u k a) (u k b) * θ k b : ℝ) : ℂ) / 2)) := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hk0 : k ≠ k₀ := Finset.ne_of_mem_erase hk
        have hm_k (a : Fin (n k)) :
            (μ_V.gaussianCondMean S_V y_vec) ⟨k, a⟩ = μ_cond k ω (u k a) := by
          rw [EuclideanSpace.gaussianCondMean_apply_of_unique μ_V hS22_psd y_vec ⟨k, a⟩]
          simp [μ_V, S_V, stepJointMean, stepJointCov, hk0]
        have hS_k (a b : Fin (n k)) :
            S_V.gaussianCondCov ⟨k, a⟩ ⟨k, b⟩ = K_cond k ω (u k a) (u k b) := by
          rw [Matrix.gaussianCondCov_apply_of_unique hS22_psd ⟨k, a⟩ ⟨k, b⟩]
          simp [S_V, stepJointCov, hk0]
        simp_rw [hm_k, hS_k]
      have htot_eq :
          Complex.exp
            ((⟪θ_tot, μ_V.gaussianCondMean S_V y_vec⟫ : ℝ) * Complex.I -
              ((θ_tot.ofLp ⬝ᵥ (S_V.gaussianCondCov *ᵥ θ_tot.ofLp) : ℝ) : ℂ) / 2) =
          ∏ k : α, Complex.exp
            ((∑ a, θ k a * (μ_V.gaussianCondMean S_V y_vec) ⟨k, a⟩ : ℝ) * Complex.I -
              ((∑ a, ∑ b, θ k a * S_V.gaussianCondCov ⟨k, a⟩ ⟨k, b⟩ * θ k b : ℝ) : ℂ) / 2) := by
        rw [← Complex.exp_sum]
        congr 1
        have hm_in : ⟪θ_tot, μ_V.gaussianCondMean S_V y_vec⟫ =
            ∑ k, ∑ a, θ k a * (μ_V.gaussianCondMean S_V y_vec) ⟨k, a⟩ := by
          simp [θ_tot, PiLp.inner_apply, Fintype.sum_sigma, mul_comm]
        have hS_in : θ_tot.ofLp ⬝ᵥ (S_V.gaussianCondCov *ᵥ θ_tot.ofLp) =
            ∑ k, ∑ a, ∑ b, θ k a * S_V.gaussianCondCov ⟨k, a⟩ ⟨k, b⟩ * θ k b := by
          simp only [θ_tot, dotProduct, Matrix.mulVec, Finset.mul_sum, Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_eq_single k]
          · refine Finset.sum_congr rfl fun b _ ↦ by simp [mul_assoc]
          · intro k' _ hk'
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            rw [Matrix.gaussianCondCov_apply_of_unique hS22_psd ⟨k, a⟩ ⟨k', b⟩]
            have hne : k ≠ k' := Ne.symm hk'
            by_cases hk0 : k = k₀ <;> by_cases hk'0 : k' = k₀
            · exact absurd (hk0.trans hk'0.symm) hne
            · simp [S_V, stepJointCov, hk0, hk'0, Ne.symm hk'0]
            · simp [S_V, stepJointCov, hk0, hk'0]
            · simp [S_V, stepJointCov, hne, hk0, hk'0]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [hm_in, hS_in, Finset.sum_sub_distrib, ← Finset.sum_div]
        push_cast; rw [← Finset.sum_mul]
      rw [htot_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀), hrem]
      dsimp only [φ_m, γ]
      rw [mul_comm _ (∏ k ∈ Finset.univ.erase k₀, _), mul_assoc]
      congr 1
      rw [← Complex.exp_add]
      congr 1
      have hm_k0 (a : Fin (n k₀)) :
          (μ_V.gaussianCondMean S_V y_vec) ⟨k₀, a⟩ =
            μ_cond k₀ ω (u k₀ a) +
              (K_cond k₀ ω (u k₀ a) (Z ω) / K_cond k₀ ω (Z ω) (Z ω)) *
                (y_vec () - μ_cond k₀ ω (Z ω)) := by
        rw [EuclideanSpace.gaussianCondMean_apply_of_unique μ_V hS22_psd y_vec ⟨k₀, a⟩]
        simp [μ_V, S_V, stepJointMean, stepJointCov]
      have hS_k0 (a b : Fin (n k₀)) :
          S_V.gaussianCondCov ⟨k₀, a⟩ ⟨k₀, b⟩ =
            krigingUpdateCov (K_cond k₀ ω) (Z ω) (u k₀ a) (u k₀ b) := by
        rw [Matrix.gaussianCondCov_apply_of_unique hS22_psd ⟨k₀, a⟩ ⟨k₀, b⟩]
        simp [S_V, stepJointCov, krigingUpdateCov_apply]
      simp_rw [hm_k0, hS_k0]
      have hsum1 : (∑ a, θ k₀ a * (μ_cond k₀ ω (u k₀ a) +
            (K_cond k₀ ω (u k₀ a) (Z ω) / K_cond k₀ ω (Z ω) (Z ω)) *
              (y_vec () - μ_cond k₀ ω (Z ω)))) =
          (∑ a, θ k₀ a * (μ_cond k₀ ω (u k₀ a) -
            (K_cond k₀ ω (u k₀ a) (Z ω) / K_cond k₀ ω (Z ω) (Z ω)) *
              μ_cond k₀ ω (Z ω))) +
          (∑ a, θ k₀ a * (K_cond k₀ ω (u k₀ a) (Z ω) / K_cond k₀ ω (Z ω) (Z ω))) * y_vec () := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hsum1]; push_cast; ring
    · simp [g₂, F_y, hy]
  rw [h_map]
  simp_rw [hinner_eval]
  have hsingle_eq : (EuclideanSpace.single (𝕜 := ℝ) () : ℝ → EuclideanSpace ℝ Unit) =
      fun y ↦ WithLp.toLp 2 (fun _ : Unit ↦ y) := by
    ext y ⟨⟩; simp
  have hsingle_meas :
      Measurable (EuclideanSpace.single (𝕜 := ℝ) () : ℝ → EuclideanSpace ℝ Unit) := by
    rw [hsingle_eq]
    exact (PiLp.continuous_toLp 2 (fun _ : Unit ↦ ℝ)).measurable.comp
      (continuous_pi fun _ ↦ continuous_id).measurable
  rw [hμ_obs_eq, show (fun y_vec : EuclideanSpace ℝ Unit ↦ F_y (y_vec ())) =
      F_y ∘ (EuclideanSpace.proj (ι := Unit) ()) from rfl,
    integral_map hsingle_meas.aemeasurable
      (hF_y_meas.comp (EuclideanSpace.proj ()).continuous.measurable).aestronglyMeasurable]
  have hsingle_eval (y : ℝ) : (F_y ∘ (EuclideanSpace.proj (ι := Unit) ()))
      (EuclideanSpace.single (𝕜 := ℝ) () y) = F_y y := by simp
  simp_rw [hsingle_eval]
  have hcongr : (fun y : ℝ ↦ F_y y) =
      B.indicator (fun y ↦ φ_m * Complex.exp ((γ * y : ℝ) * Complex.I)) := by
    ext y; by_cases hy : y ∈ B <;> simp [F_y, hy, Set.indicator_of_mem, Set.indicator_of_notMem]
  rw [hcongr, integral_indicator hB]

private lemma exists_simpleFunc_approx_real {Ω : Type*} {m : MeasurableSpace Ω}
    {γ : Ω → ℝ} (hγ : Measurable[m] γ) :
    ∃ (γ_fn : ℕ → Ω → ℝ) (R_set : ℕ → Finset ℝ),
      (∀ j ω, γ_fn j ω ∈ R_set j) ∧
      (∀ j c, MeasurableSet[m] (γ_fn j ⁻¹' {c})) ∧
      (∀ j, Measurable[m] (γ_fn j)) ∧
      (∀ ω, Tendsto (fun j ↦ γ_fn j ω) atTop (𝓝 (γ ω))) := by
  by_cases hΩ : IsEmpty Ω
  · exact ⟨fun _ ω ↦ hΩ.elim ω, fun _ ↦ ∅, fun _ ω ↦ hΩ.elim ω,
      fun _ _ ↦ by convert MeasurableSet.empty; ext ω; exact hΩ.elim ω,
      fun _ ↦ Subsingleton.measurable, fun ω ↦ hΩ.elim ω⟩
  obtain ⟨ω₀⟩ := not_isEmpty_iff.mp hΩ
  let sf (j : ℕ) : SimpleFunc Ω ℝ :=
    SimpleFunc.approxOn γ hγ Set.univ (γ ω₀) (Set.mem_univ _) j
  exact ⟨fun j ω ↦ sf j ω, fun j ↦ (sf j).range, fun j ω ↦ (sf j).mem_range_self ω,
    fun j c ↦ (sf j).measurableSet_fiber c, fun j ↦ (sf j).measurable,
    fun ω ↦ SimpleFunc.tendsto_approxOn hγ (Set.mem_univ _) (by simp)⟩

private lemma integral_simpleFunc_piece {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ}
    {A : Set Ω} (hA : MeasurableSet A)
    {γ_j : Ω → ℝ} {R : Finset ℝ}
    (hγ_mem : ∀ ω, γ_j ω ∈ R) (hγ_fiber : ∀ c : ℝ, MeasurableSet (γ_j ⁻¹' {c}))
    (F : ℝ → Ω → ℂ)
    (hF_diag_int : IntegrableOn (fun ω ↦ F (γ_j ω) ω) A P) :
    ∫ ω in A, F (γ_j ω) ω ∂P = ∑ c ∈ R, ∫ ω in A ∩ γ_j ⁻¹' {c}, F c ω ∂P := by
  have hA_eq : A = ⋃ c ∈ R, (A ∩ γ_j ⁻¹' {c}) := by
    ext ω; constructor
    · intro hω
      exact Set.mem_biUnion (hγ_mem ω) ⟨hω, rfl⟩
    · intro hω
      rcases Set.mem_iUnion₂.mp hω with ⟨_, _, hAω, _⟩
      exact hAω
  have hdisj : (R : Set ℝ).PairwiseDisjoint (fun c ↦ A ∩ γ_j ⁻¹' {c}) := fun c₁ _ c₂ _ hne ↦
    Set.disjoint_left.mpr fun ω ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (h1.symm.trans h2)
  have hpart_int : ∀ c ∈ R, IntegrableOn (fun ω ↦ F (γ_j ω) ω) (A ∩ γ_j ⁻¹' {c}) P :=
    fun c _ ↦ hF_diag_int.mono_set Set.inter_subset_left
  conv_lhs => rw [hA_eq]
  rw [integral_biUnion_finset R (fun c _ ↦ hA.inter (hγ_fiber c)) hdisj hpart_int]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  refine setIntegral_congr_fun (hA.inter (hγ_fiber c)) fun ω hω ↦ ?_
  have hc : γ_j ω = c := hω.2
  rw [hc]

private lemma stepObsFactor_disintegration {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsFiniteMeasure P] (hm : m ≤ mΩ)
    {Y : Ω → ℝ} (hY_meas : Measurable[mΩ] Y)
    (ν_obs : @Kernel Ω ℝ m _) [hν_markov : @IsMarkovKernel Ω ℝ m _ ν_obs]
    (hcf_Y : ∀ ζ : ℝ,
      P[fun ω ↦ Complex.exp ((Y ω * ζ : ℝ) * Complex.I) | m] =ᵐ[P]
        fun ω ↦ charFun (ν_obs ω) ζ)
    {φ : Ω → ℂ} (hφ_meas : Measurable[m] φ) (hφ_norm : ∀ ω, ‖φ ω‖ ≤ 1)
    {γ : Ω → ℝ} (hγ_meas : Measurable[m] γ)
    {A : Set Ω} (hA : MeasurableSet[m] A) {B : Set ℝ} (hB : MeasurableSet B) :
    ∫ ω in A ∩ Y ⁻¹' B, φ ω * Complex.exp ((γ ω * Y ω : ℝ) * Complex.I) ∂P =
      ∫ ω in A, φ ω * (∫ y in B, Complex.exp ((γ ω * y : ℝ) * Complex.I) ∂(ν_obs ω)) ∂P := by
  classical
  let _ : MeasurableSpace Ω := mΩ
  have hA_mΩ : MeasurableSet A := hm A hA
  have hB_mΩ : MeasurableSet (Y ⁻¹' B) := hY_meas hB
  have hφ_mΩ : Measurable φ := hφ_meas.mono hm le_rfl
  have hφ_sm : StronglyMeasurable[m] φ := hφ_meas.stronglyMeasurable
  have h_const (c : ℝ) (E₀ : Set Ω) (hE₀ : MeasurableSet[m] E₀) :
      ∫ ω in E₀ ∩ Y ⁻¹' B, φ ω * Complex.exp ((c * Y ω : ℝ) * Complex.I) ∂P =
        ∫ ω in E₀, φ ω * (∫ y in B, Complex.exp ((c * y : ℝ) * Complex.I) ∂(ν_obs ω)) ∂P := by
    let g_c (y : ℝ) : ℂ := if y ∈ B then Complex.exp ((c * y : ℝ) * Complex.I) else 0
    have hg_c_meas : Measurable g_c :=
      Measurable.ite hB (Continuous.measurable (by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp ((c * y : ℝ) * Complex.I))) measurable_const
    have hcf_Y' (ζ : ℝ) :
        P[fun ω ↦ Complex.exp (⟪Y ω, ζ⟫ * Complex.I) | m] =ᵐ[P] fun ω ↦ charFun (ν_obs ω) ζ := by
      have heq : (fun ω ↦ Complex.exp (⟪Y ω, ζ⟫ * Complex.I)) =
          fun ω ↦ Complex.exp ((Y ω * ζ : ℝ) * Complex.I) := by
        ext ω; simp [RCLike.inner_apply, conj_trivial, mul_comm]
      rw [heq]; exact hcf_Y ζ
    have h_ce_g := condExp_comp_eq_integral_of_condExp_charFun hm hY_meas.aemeasurable
      ν_obs hcf_Y' hg_c_meas.stronglyMeasurable (C := 1) fun y ↦ by
        dsimp [g_c]
        split_ifs
        · exact (Complex.norm_exp_ofReal_mul_I _).le
        · simp
    have hg_c_int : Integrable (g_c ∘ Y) P :=
      Integrable.of_bound (hg_c_meas.aestronglyMeasurable.comp_aemeasurable hY_meas.aemeasurable) 1
        (Eventually.of_forall fun ω ↦ by
          dsimp [g_c]
          split_ifs
          · exact (Complex.norm_exp_ofReal_mul_I _).le
          · simp)
    have h_pull := condExp_complex_mul_of_stronglyMeasurable_left hm hφ_sm zero_le_one
      hφ_norm hg_c_int fun ω ↦ by
        dsimp [g_c]
        split_ifs
        · exact (Complex.norm_exp_ofReal_mul_I _).le
        · simp
    have h_lhs_int : Integrable (fun ω ↦ φ ω * (g_c ∘ Y) ω) P :=
      Integrable.of_bound ((hφ_sm.mono hm).aestronglyMeasurable.mul
        hg_c_int.aestronglyMeasurable) 1 (Eventually.of_forall fun ω ↦ by
          rw [norm_mul]
          refine (mul_le_mul (hφ_norm ω) ?_ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
          dsimp [g_c]
          split_ifs
          · exact (Complex.norm_exp_ofReal_mul_I _).le
          · simp)
    have hE₀_mΩ : MeasurableSet E₀ := hm E₀ hE₀
    calc
      ∫ ω in E₀ ∩ Y ⁻¹' B, φ ω * Complex.exp ((c * Y ω : ℝ) * Complex.I) ∂P
        = ∫ ω in E₀, φ ω * (g_c ∘ Y) ω ∂P := by
          rw [← setIntegral_indicator hB_mΩ]
          refine setIntegral_congr_fun hE₀_mΩ fun ω _ ↦ ?_
          by_cases hω : Y ω ∈ B <;> simp [g_c, hω, Set.indicator_of_mem, Set.indicator_of_notMem]
      _ = ∫ ω in E₀, P[fun ω' ↦ φ ω' * (g_c ∘ Y) ω' | m] ω ∂P :=
          (setIntegral_condExp hm h_lhs_int hE₀).symm
      _ = ∫ ω in E₀, φ ω * (∫ y, g_c y ∂(ν_obs ω)) ∂P := by
          refine setIntegral_congr_ae hE₀_mΩ ?_
          filter_upwards [h_pull, h_ce_g] with ω h1 h2 _
          rw [h1, h2]
      _ = ∫ ω in E₀, φ ω * (∫ y in B, Complex.exp ((c * y : ℝ) * Complex.I) ∂(ν_obs ω)) ∂P := by
          refine setIntegral_congr_fun hE₀_mΩ fun ω _ ↦ ?_
          congr 1
          rw [← integral_indicator hB]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          by_cases hy : y ∈ B <;> simp [g_c, hy, Set.indicator_of_mem, Set.indicator_of_notMem]
  obtain ⟨γ_fn, R_set, hγ_mem, hγ_fiber, hγ_fn_m, hγ_tend⟩ := exists_simpleFunc_approx_real hγ_meas
  have h_inner_sm (c : ℝ) :
      StronglyMeasurable (fun ω ↦ ∫ y in B, Complex.exp ((c * y : ℝ) * Complex.I) ∂(ν_obs ω)) := by
    let g_c (y : ℝ) : ℂ := if y ∈ B then Complex.exp ((c * y : ℝ) * Complex.I) else 0
    have hg_c_sm : StronglyMeasurable g_c :=
      (Measurable.ite hB (Continuous.measurable (by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp ((c * y : ℝ) * Complex.I))) measurable_const).stronglyMeasurable
    have hcongr : (fun ω ↦ ∫ y in B, Complex.exp ((c * y : ℝ) * Complex.I) ∂(ν_obs ω)) =
        fun ω ↦ ∫ y, g_c y ∂(ν_obs ω) := by
      ext ω; rw [← integral_indicator hB]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ B <;> simp [g_c, hy, Set.indicator_of_mem, Set.indicator_of_notMem]
    rw [hcongr]
    exact hg_c_sm.integral_kernel.mono hm
  have h_inner_bound (c : ℝ) (ω : Ω) :
      ‖∫ y in B, Complex.exp ((c * y : ℝ) * Complex.I) ∂(ν_obs ω)‖ ≤ 1 := by
    have _ : IsProbabilityMeasure (ν_obs ω) := IsMarkovKernel.isProbabilityMeasure ω
    calc
      ‖∫ y in B, Complex.exp ((c * y : ℝ) * Complex.I) ∂(ν_obs ω)‖
        ≤ ∫ y in B, ‖Complex.exp ((c * y : ℝ) * Complex.I)‖ ∂(ν_obs ω) :=
          norm_integral_le_integral_norm _
      _ = (ν_obs ω).real B := by
          simp_rw [Complex.norm_exp_ofReal_mul_I]
          simp
      _ ≤ 1 := measureReal_le_one
  have hrhs_asm (j : ℕ) :
      AEStronglyMeasurable
        (fun ω ↦ φ ω * (∫ y in B, Complex.exp ((γ_fn j ω * y : ℝ) * Complex.I) ∂(ν_obs ω))) P := by
    have hdecomp :
        (fun ω ↦ φ ω * (∫ y in B, Complex.exp ((γ_fn j ω * y : ℝ) * Complex.I) ∂(ν_obs ω))) =
          fun ω ↦ ∑ c ∈ R_set j, (γ_fn j ⁻¹' {c}).indicator (fun ω' ↦
            φ ω' * ∫ y in B, Complex.exp ((c * y : ℝ) * Complex.I) ∂(ν_obs ω')) ω := by
      ext ω
      rw [Finset.sum_eq_single (γ_fn j ω)]
      · simp
      · intro c _ hc; rw [Set.indicator_of_notMem]; simpa using hc.symm
      · intro hmem; exact absurd (hγ_mem j ω) hmem
    rw [hdecomp]
    refine Finset.aestronglyMeasurable_fun_sum (R_set j) fun c _ ↦ ?_
    exact (hφ_mΩ.aestronglyMeasurable.mul (h_inner_sm c).aestronglyMeasurable).indicator
      (hm _ (hγ_fiber j c))
  have hlhs_asm (j : ℕ) :
      AEStronglyMeasurable (fun ω ↦ φ ω * Complex.exp ((γ_fn j ω * Y ω : ℝ) * Complex.I)) P := by
    have hγj_mΩ : Measurable (γ_fn j) := (hγ_fn_m j).mono hm le_rfl
    exact (hφ_mΩ.mul ((Continuous.measurable (by fun_prop : Continuous fun r : ℝ ↦
      Complex.exp ((r : ℝ) * Complex.I))).comp (hγj_mΩ.mul hY_meas))).aestronglyMeasurable
  have h_step (j : ℕ) :
      ∫ ω in A ∩ Y ⁻¹' B, φ ω * Complex.exp ((γ_fn j ω * Y ω : ℝ) * Complex.I) ∂P =
        ∫ ω in A, φ ω * (∫ y in B, Complex.exp ((γ_fn j ω * y : ℝ) * Complex.I) ∂(ν_obs ω)) ∂P := by
    have hlhs_int : IntegrableOn
        (fun ω ↦ φ ω * Complex.exp ((γ_fn j ω * Y ω : ℝ) * Complex.I)) (A ∩ Y ⁻¹' B) P :=
      (Integrable.of_bound (hlhs_asm j) 1 (Eventually.of_forall fun ω ↦ by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hφ_norm ω)).integrableOn
    have hrhs_int : IntegrableOn
        (fun ω ↦ φ ω * (∫ y in B, Complex.exp ((γ_fn j ω * y : ℝ) * Complex.I) ∂(ν_obs ω))) A P :=
      (Integrable.of_bound (hrhs_asm j) 1 (Eventually.of_forall fun ω ↦ by
        rw [norm_mul]
        exact (mul_le_mul (hφ_norm ω) (h_inner_bound (γ_fn j ω) ω) (norm_nonneg _)
          zero_le_one).trans_eq (one_mul 1))).integrableOn
    rw [integral_simpleFunc_piece (hA_mΩ.inter hB_mΩ) (hγ_mem j) (fun c ↦ hm _ (hγ_fiber j c))
        (fun c ω ↦ φ ω * Complex.exp ((c * Y ω : ℝ) * Complex.I)) hlhs_int,
      integral_simpleFunc_piece hA_mΩ (hγ_mem j) (fun c ↦ hm _ (hγ_fiber j c))
        (fun c ω ↦ φ ω * (∫ y in B, Complex.exp ((c * y : ℝ) * Complex.I) ∂(ν_obs ω))) hrhs_int]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Set.inter_right_comm]
    exact h_const c (A ∩ γ_fn j ⁻¹' {c}) (hA.inter (hγ_fiber j c))
  have h_lhs_tend : Tendsto
      (fun j ↦ ∫ ω in A ∩ Y ⁻¹' B, φ ω * Complex.exp ((γ_fn j ω * Y ω : ℝ) * Complex.I) ∂P)
      atTop (𝓝 (∫ ω in A ∩ Y ⁻¹' B, φ ω * Complex.exp ((γ ω * Y ω : ℝ) * Complex.I) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun j ↦ (hlhs_asm j).restrict) integrableOn_const
      (fun j ↦ Eventually.of_forall fun ω ↦ by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hφ_norm ω)
      (Eventually.of_forall fun ω ↦ Filter.Tendsto.const_mul (φ ω)
        ((by fun_prop : Continuous fun r : ℝ ↦
          Complex.exp ((r * Y ω : ℝ) * Complex.I)).continuousAt.tendsto.comp (hγ_tend ω)))
  have h_rhs_tend : Tendsto
      (fun j ↦ ∫ ω in A,
        φ ω * (∫ y in B, Complex.exp ((γ_fn j ω * y : ℝ) * Complex.I) ∂(ν_obs ω)) ∂P)
      atTop (𝓝 (∫ ω in A,
        φ ω * (∫ y in B, Complex.exp ((γ ω * y : ℝ) * Complex.I) ∂(ν_obs ω)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun j ↦ (hrhs_asm j).restrict) integrableOn_const
      (fun j ↦ Eventually.of_forall fun ω ↦ by
        rw [norm_mul]
        exact (mul_le_mul (hφ_norm ω) (h_inner_bound (γ_fn j ω) ω) (norm_nonneg _)
          zero_le_one).trans_eq (one_mul 1))
      (Eventually.of_forall fun ω ↦ Filter.Tendsto.const_mul (φ ω) ?_)
    have _ : IsProbabilityMeasure (ν_obs ω) := IsMarkovKernel.isProbabilityMeasure ω
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun j ↦ (Continuous.measurable (by fun_prop : Continuous fun r : ℝ ↦
        Complex.exp ((γ_fn j ω * r : ℝ) * Complex.I))).aestronglyMeasurable.restrict)
      integrableOn_const
      (fun j ↦ Eventually.of_forall fun y ↦ by rw [Complex.norm_exp_ofReal_mul_I])
      (Eventually.of_forall fun y ↦ ((by fun_prop : Continuous fun r : ℝ ↦
        Complex.exp ((r * y : ℝ) * Complex.I)).continuousAt.tendsto.comp (hγ_tend ω)))
  exact tendsto_nhds_unique (h_lhs_tend.congr h_step) h_rhs_tend

namespace IsCondIndepGaussianFamily

/-- **One-step sequential Gaussian conditioning update (`snoc_obs`)**: given an `m`-conditionally
independent Gaussian process family `h` and an `m`-measurable random evaluation site
`Z : Ω → T k₀`, adjoining the new observation `Y ω := f k₀ (Z ω) ω` to form
`m' := m ⊔ MeasurableSpace.comap Y inferInstance` yields an `m'`-conditionally independent
Gaussian process family with unchanged components for `k ≠ k₀` and one-step kriging updates
`krigingUpdateMean` and `krigingUpdateCov` for `k = k₀`. -/
theorem snoc_obs {α Ω : Type*} [Fintype α] [DecidableEq α] {T : α → Type*}
    {mΩ m : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsFiniteMeasure P]
    {f : ∀ k : α, T k → Ω → ℝ} {μ_cond : ∀ k : α, Ω → T k → ℝ}
    {K_cond : ∀ k : α, Ω → T k → T k → ℝ}
    (h : IsCondIndepGaussianFamily m f μ_cond K_cond P)
    (k₀ : α) [PseudoMetricSpace (T k₀)] [SecondCountableTopology (T k₀)]
    [MeasurableSpace (T k₀)] [BorelSpace (T k₀)]
    (hf_cont : ∀ ω, Continuous (f k₀ · ω))
    (hμ_cont : ∀ ω, Continuous (μ_cond k₀ ω))
    (hK_cont : ∀ ω, Continuous (Function.uncurry (K_cond k₀ ω)))
    {Z : Ω → T k₀} (hZ : Measurable[m] Z)
    {Y : Ω → ℝ} (hY_eq : ∀ ω, Y ω = f k₀ (Z ω) ω) (hY_meas : Measurable[mΩ] Y) :
    let m' : MeasurableSpace Ω := m ⊔ MeasurableSpace.comap Y inferInstance
    let μ_next : ∀ k : α, Ω → T k → ℝ := fun k ω s ↦
      if hk : k = k₀ then
        krigingUpdateMean (μ_cond k₀ ω) (K_cond k₀ ω) (Z ω) (Y ω) (hk ▸ s)
      else μ_cond k ω s
    let K_next : ∀ k : α, Ω → T k → T k → ℝ := fun k ω s t ↦
      if hk : k = k₀ then
        krigingUpdateCov (K_cond k₀ ω) (Z ω) (hk ▸ s) (hk ▸ t)
      else K_cond k ω s t
    IsCondIndepGaussianFamily m' f μ_next K_next P := by
  classical
  let m' : MeasurableSpace Ω := m ⊔ MeasurableSpace.comap Y inferInstance
  let _ : MeasurableSpace Ω := mΩ
  let μ_next : ∀ k : α, Ω → T k → ℝ := fun k ω s ↦
    if hk : k = k₀ then
      krigingUpdateMean (μ_cond k₀ ω) (K_cond k₀ ω) (Z ω) (Y ω) (hk ▸ s)
    else μ_cond k ω s
  let K_next : ∀ k : α, Ω → T k → T k → ℝ := fun k ω s t ↦
    if hk : k = k₀ then
      krigingUpdateCov (K_cond k₀ ω) (Z ω) (hk ▸ s) (hk ▸ t)
    else K_cond k ω s t
  have hm' : m' ≤ mΩ := sup_le h.le hY_meas.comap_le
  have hm_m' : m ≤ m' := le_sup_left
  have hY_m' : Measurable[m'] Y := Measurable.mono (comap_measurable Y) le_sup_right le_rfl
  have hμZ_m : Measurable[m] (fun ω ↦ μ_cond k₀ ω (Z ω)) :=
    measurable_eval_continuous (h.measurable_mean k₀) hμ_cont hZ
  have hKZ_m : Measurable[m] (fun ω ↦ K_cond k₀ ω (Z ω) (Z ω)) :=
    measurable_eval_continuous (S := T k₀ × T k₀)
      (fun p ↦ h.measurable_cov k₀ p.1 p.2) hK_cont (hZ.prodMk hZ)
  have hK1_m (s : T k₀) : Measurable[m] (fun ω ↦ K_cond k₀ ω s (Z ω)) :=
    measurable_eval_continuous (h.measurable_cov k₀ s)
      (fun ω ↦ (hK_cont ω).comp (continuous_const.prodMk continuous_id)) hZ
  have hK2_m (t : T k₀) : Measurable[m] (fun ω ↦ K_cond k₀ ω (Z ω) t) := by
    have heq : (fun ω ↦ K_cond k₀ ω (Z ω) t) = fun ω ↦ K_cond k₀ ω t (Z ω) := by
      ext ω; exact (h.isCovarianceKernel ω k₀).symm (Z ω) t
    rw [heq]; exact hK1_m t
  have hμ_next_m (k : α) (t : T k) : Measurable[m'] (fun ω ↦ μ_next k ω t) := by
    let _ : MeasurableSpace Ω := m'
    by_cases hk : k = k₀
    · subst hk
      have heq : (fun ω ↦ μ_next k ω t) = fun ω ↦
          μ_cond k ω t + (K_cond k ω t (Z ω) / K_cond k ω (Z ω) (Z ω)) *
            (Y ω - μ_cond k ω (Z ω)) := by
        ext ω; simp [μ_next, krigingUpdateMean_apply]
      rw [heq]
      exact ((h.measurable_mean k t).mono hm_m' le_rfl).add
        ((((hK1_m t).mono hm_m' le_rfl).div (hKZ_m.mono hm_m' le_rfl)).mul
          (hY_m'.sub (hμZ_m.mono hm_m' le_rfl)))
    · have heq : (fun ω ↦ μ_next k ω t) = fun ω ↦ μ_cond k ω t := by
        ext ω; simp [μ_next, hk]
      rw [heq]; exact (h.measurable_mean k t).mono hm_m' le_rfl
  have hK_next_m (k : α) (s t : T k) : Measurable[m'] (fun ω ↦ K_next k ω s t) := by
    let _ : MeasurableSpace Ω := m'
    by_cases hk : k = k₀
    · subst hk
      have heq : (fun ω ↦ K_next k ω s t) = fun ω ↦
          K_cond k ω s t -
            (K_cond k ω s (Z ω) * K_cond k ω (Z ω) t) / K_cond k ω (Z ω) (Z ω) := by
        ext ω; simp [K_next, krigingUpdateCov_apply]
      rw [heq]
      exact ((h.measurable_cov k s t).mono hm_m' le_rfl).sub
        ((((hK1_m s).mono hm_m' le_rfl).mul ((hK2_m t).mono hm_m' le_rfl)).div
          (hKZ_m.mono hm_m' le_rfl))
    · have heq : (fun ω ↦ K_next k ω s t) = fun ω ↦ K_cond k ω s t := by
        ext ω; simp [K_next, hk]
      rw [heq]; exact (h.measurable_cov k s t).mono hm_m' le_rfl
  have hK_next_cov (ω : Ω) (k : α) : IsCovarianceKernel (K_next k ω) := by
    by_cases hk : k = k₀
    · subst hk
      have heq : K_next k ω = krigingUpdateCov (K_cond k ω) (Z ω) := by
        ext s t; simp [K_next]
      rw [heq]; exact isCovarianceKernel_krigingUpdateCov (h.isCovarianceKernel ω k) (Z ω)
    · have heq : K_next k ω = K_cond k ω := by ext s t; simp [K_next, hk]
      rw [heq]; exact h.isCovarianceKernel ω k
  rw [isCondIndepGaussianFamily_iff]
  refine ⟨hm', h.aemeasurable, hμ_next_m, hK_next_m, hK_next_cov, fun n u θ ↦ ?_⟩
  let Φ (ω : Ω) : ℂ :=
    Complex.exp ((∑ k, ∑ a, θ k a * f k (u k a) ω : ℝ) * Complex.I)
  let Ψ (ω : Ω) : ℂ :=
    ∏ k : α, Complex.exp
      ((∑ a, θ k a * μ_next k ω (u k a) : ℝ) * Complex.I -
        ((∑ a, ∑ b, θ k a * K_next k ω (u k a) (u k b) * θ k b : ℝ) : ℂ) / 2)
  have hΦ_int : Integrable Φ P := by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ by
      dsimp [Φ]; rw [Complex.norm_exp_ofReal_mul_I])
    have hm_sum : AEMeasurable (fun ω ↦ ∑ k, ∑ a, θ k a * f k (u k a) ω) P :=
      Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
        Finset.aemeasurable_fun_sum Finset.univ fun a _ ↦
          (h.aemeasurable k (u k a)).const_mul (θ k a)
    exact ((Continuous.measurable (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp ((x : ℝ) * Complex.I))).comp_aemeasurable hm_sum).aestronglyMeasurable
  have hΨ_meas_m' : Measurable[m'] Ψ := by
    let _ : MeasurableSpace Ω := m'
    refine Finset.measurable_prod Finset.univ fun k _ ↦ ?_
    have hm1 : Measurable[m'] (fun ω ↦ ∑ a, θ k a * μ_next k ω (u k a)) :=
      Finset.measurable_sum Finset.univ fun a _ ↦ (hμ_next_m k (u k a)).const_mul (θ k a)
    have hm2 : Measurable[m'] (fun ω ↦ ∑ a, ∑ b, θ k a * K_next k ω (u k a) (u k b) * θ k b) :=
      Finset.measurable_sum Finset.univ fun a _ ↦
        Finset.measurable_sum Finset.univ fun b _ ↦
          ((hK_next_m k (u k a) (u k b)).const_mul (θ k a)).mul_const (θ k b)
    exact (Continuous.measurable (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      Complex.exp ((p.1 : ℂ) * Complex.I - (p.2 : ℂ) / 2))).comp (hm1.prodMk hm2)
  have hΨ_norm (ω : Ω) : ‖Ψ ω‖ ≤ 1 := by
    dsimp [Ψ]
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun k _ ↦ norm_nonneg _) fun k _ ↦ ?_
    rw [Complex.norm_exp]
    have hre : ((∑ a, θ k a * μ_next k ω (u k a) : ℝ) * Complex.I -
        ((∑ a, ∑ b, θ k a * K_next k ω (u k a) (u k b) * θ k b : ℝ) : ℂ) / 2).re =
        -((∑ a, ∑ b, θ k a * K_next k ω (u k a) (u k b) * θ k b) / 2) := by
      simp [Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re]
    rw [hre, Real.exp_le_one_iff, neg_nonpos]
    refine div_nonneg ?_ zero_le_two
    have hpsd := (hK_next_cov ω k).posSemidef_kernelGramMatrix (u k)
    have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (θ k)
    simpa [dotProduct, Matrix.mulVec, kernelGramMatrix_apply, Finset.mul_sum, mul_assoc] using hquad
  have hΨ_int : Integrable Ψ P :=
    Integrable.of_bound ((hΨ_meas_m'.mono hm' le_rfl).aestronglyMeasurable) 1
      (Eventually.of_forall hΨ_norm)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm' hΦ_int
    (fun _ _ _ ↦ hΨ_int.integrableOn) (fun E hE _ ↦ ?_)
    hΨ_meas_m'.stronglyMeasurable.aestronglyMeasurable).symm
  have h_rect (A : Set Ω) (hA : MeasurableSet[m] A) (B : Set ℝ) (hB : MeasurableSet B) :
      ∫ ω in A ∩ Y ⁻¹' B, Φ ω ∂P = ∫ ω in A ∩ Y ⁻¹' B, Ψ ω ∂P := by
    have hA_mΩ : MeasurableSet A := h.le A hA
    have hB_mΩ : MeasurableSet (Y ⁻¹' B) := hY_meas hB
    let V (ω : Ω) : EuclideanSpace ℝ (StepIdx n) :=
      WithLp.toLp 2 (Sum.elim (fun p : Σ k : α, Fin (n k) ↦ f p.1 (u p.1 p.2) ω)
        (fun _ : Unit ↦ Y ω))
    have hV_meas : AEMeasurable V P := by
      refine (@WithLp.measurable_toLp 2 (StepIdx n → ℝ) _).comp_aemeasurable ?_
      refine AEMeasurable.of_eval fun x ↦ ?_
      rcases x with p | ⟨⟩
      · exact h.aemeasurable p.1 (u p.1 p.2)
      · exact hY_meas.aemeasurable
    let ν := stepJointKernel μ_cond K_cond k₀ Z n u h.measurable_mean h.measurable_cov
      hμZ_m hKZ_m hK1_m hK2_m
    have hν_apply (ω : Ω) :
        ν ω = multivariateGaussian (stepJointMean μ_cond k₀ Z n u ω)
          (stepJointCov K_cond k₀ Z n u ω) := rfl
    have _ : @IsMarkovKernel Ω (EuclideanSpace ℝ (StepIdx n)) m _ ν :=
      ⟨fun ω ↦ by rw [hν_apply]; infer_instance⟩
    have hcf_V (ξ : EuclideanSpace ℝ (StepIdx n)) :
        P[fun ω ↦ Complex.exp (⟪V ω, ξ⟫ * Complex.I) | m] =ᵐ[P] fun ω ↦ charFun (ν ω) ξ := by
      let θ_k (k : α) (a : Fin (n k)) : ℝ := ξ (Sum.inl ⟨k, a⟩)
      let η : ℝ := ξ (Sum.inr ())
      have heval := h.eval_measurable k₀ hf_cont hμ_cont hK_cont hZ u θ_k η
      have hin (ω : Ω) :
          ⟪V ω, ξ⟫ = (∑ k, ∑ a, θ_k k a * f k (u k a) ω) + η * f k₀ (Z ω) ω := by
        simp [V, PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sigma, θ_k, η, hY_eq]
      simp_rw [hin]
      refine heval.trans (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [hν_apply]
      exact (stepJointCharFun_eq ω (h.isCovarianceKernel ω) k₀ Z n u ξ).symm
    let γ (ω : Ω) : ℝ :=
      ∑ a : Fin (n k₀), θ k₀ a * (K_cond k₀ ω (u k₀ a) (Z ω) / K_cond k₀ ω (Z ω) (Z ω))
    let φ_m (ω : Ω) : ℂ :=
      (∏ k ∈ Finset.univ.erase k₀, Complex.exp
        ((∑ a, θ k a * μ_cond k ω (u k a) : ℝ) * Complex.I -
          ((∑ a, ∑ b, θ k a * K_cond k ω (u k a) (u k b) * θ k b : ℝ) : ℂ) / 2)) *
      Complex.exp
        (((∑ a, θ k₀ a * (μ_cond k₀ ω (u k₀ a) -
            (K_cond k₀ ω (u k₀ a) (Z ω) / K_cond k₀ ω (Z ω) (Z ω)) *
              μ_cond k₀ ω (Z ω))) : ℝ) * Complex.I -
          ((∑ a, ∑ b, θ k₀ a *
            krigingUpdateCov (K_cond k₀ ω) (Z ω) (u k₀ a) (u k₀ b) * θ k₀ b : ℝ) : ℂ) / 2)
    have hΨ_eq (ω : Ω) : Ψ ω = φ_m ω * Complex.exp ((γ ω * Y ω : ℝ) * Complex.I) := by
      dsimp only [Ψ, φ_m, γ]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
      have hrem : (∏ k ∈ Finset.univ.erase k₀, Complex.exp
          ((∑ a, θ k a * μ_next k ω (u k a) : ℝ) * Complex.I -
            ((∑ a, ∑ b, θ k a * K_next k ω (u k a) (u k b) * θ k b : ℝ) : ℂ) / 2)) =
          (∏ k ∈ Finset.univ.erase k₀, Complex.exp
            ((∑ a, θ k a * μ_cond k ω (u k a) : ℝ) * Complex.I -
              ((∑ a, ∑ b, θ k a * K_cond k ω (u k a) (u k b) * θ k b : ℝ) : ℂ) / 2)) := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hk0 : k ≠ k₀ := Finset.ne_of_mem_erase hk
        simp [μ_next, K_next, hk0]
      rw [hrem, mul_comm _ (∏ k ∈ Finset.univ.erase k₀, _), mul_assoc]
      congr 1
      have hm0 (a : Fin (n k₀)) : μ_next k₀ ω (u k₀ a) =
          μ_cond k₀ ω (u k₀ a) +
            (K_cond k₀ ω (u k₀ a) (Z ω) / K_cond k₀ ω (Z ω) (Z ω)) *
              (Y ω - μ_cond k₀ ω (Z ω)) := by
        simp [μ_next, krigingUpdateMean_apply]
      have hK0 (a b : Fin (n k₀)) : K_next k₀ ω (u k₀ a) (u k₀ b) =
          krigingUpdateCov (K_cond k₀ ω) (Z ω) (u k₀ a) (u k₀ b) := by
        simp [K_next]
      simp_rw [hm0, hK0]
      rw [← Complex.exp_add]
      congr 1
      have hsum1 : (∑ a, θ k₀ a * (μ_cond k₀ ω (u k₀ a) +
            (K_cond k₀ ω (u k₀ a) (Z ω) / K_cond k₀ ω (Z ω) (Z ω)) *
              (Y ω - μ_cond k₀ ω (Z ω)))) =
          (∑ a, θ k₀ a * (μ_cond k₀ ω (u k₀ a) -
            (K_cond k₀ ω (u k₀ a) (Z ω) / K_cond k₀ ω (Z ω) (Z ω)) *
              μ_cond k₀ ω (Z ω))) +
          (∑ a, θ k₀ a * (K_cond k₀ ω (u k₀ a) (Z ω) / K_cond k₀ ω (Z ω) (Z ω))) * Y ω := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hsum1]; push_cast; ring
    have hγ_m : Measurable[m] γ :=
      Finset.measurable_sum Finset.univ fun a _ ↦ ((hK1_m (u k₀ a)).div hKZ_m).const_mul (θ k₀ a)
    have hφ_m_meas : Measurable[m] φ_m := by
      let _ : MeasurableSpace Ω := m
      refine Measurable.mul ?_ ?_
      · refine Finset.measurable_prod (Finset.univ.erase k₀) fun k _ ↦ ?_
        have hk1 : Measurable[m] (fun ω ↦ ∑ a, θ k a * μ_cond k ω (u k a)) :=
          Finset.measurable_sum Finset.univ fun a _ ↦ (h.measurable_mean k (u k a)).const_mul _
        have hk2 : Measurable[m]
            (fun ω ↦ ∑ a, ∑ b, θ k a * K_cond k ω (u k a) (u k b) * θ k b) :=
          Finset.measurable_sum Finset.univ fun a _ ↦
            Finset.measurable_sum Finset.univ fun b _ ↦
              ((h.measurable_cov k (u k a) (u k b)).const_mul _).mul_const _
        exact (Continuous.measurable (by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Complex.exp ((p.1 : ℂ) * Complex.I - (p.2 : ℂ) / 2))).comp (hk1.prodMk hk2)
      · have h01 : Measurable[m] (fun ω ↦ ∑ a, θ k₀ a * (μ_cond k₀ ω (u k₀ a) -
            (K_cond k₀ ω (u k₀ a) (Z ω) / K_cond k₀ ω (Z ω) (Z ω)) *
              μ_cond k₀ ω (Z ω))) :=
          Finset.measurable_sum Finset.univ fun a _ ↦
            ((h.measurable_mean k₀ (u k₀ a)).sub
              (((hK1_m (u k₀ a)).div hKZ_m).mul hμZ_m)).const_mul _
        have h02 : Measurable[m] (fun ω ↦ ∑ a, ∑ b, θ k₀ a *
            krigingUpdateCov (K_cond k₀ ω) (Z ω) (u k₀ a) (u k₀ b) * θ k₀ b) := by
          refine Finset.measurable_sum Finset.univ fun a _ ↦
            Finset.measurable_sum Finset.univ fun b _ ↦ ?_
          have hK_cov_m : Measurable[m]
              (fun ω ↦ krigingUpdateCov (K_cond k₀ ω) (Z ω) (u k₀ a) (u k₀ b)) := by
            simp_rw [krigingUpdateCov_apply]
            exact (h.measurable_cov k₀ (u k₀ a) (u k₀ b)).sub
              (((hK1_m (u k₀ a)).mul (hK2_m (u k₀ b))).div hKZ_m)
          exact (hK_cov_m.const_mul _).mul_const _
        exact (Continuous.measurable (by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Complex.exp ((p.1 : ℂ) * Complex.I - (p.2 : ℂ) / 2))).comp (h01.prodMk h02)
    have hφ_norm (ω : Ω) : ‖φ_m ω‖ ≤ 1 := by
      dsimp only [φ_m]
      rw [norm_mul, norm_prod]
      refine (mul_le_mul (Finset.prod_le_one₀ (fun k _ ↦ norm_nonneg _) fun k _ ↦ ?_)
        ?_ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      · rw [Complex.norm_exp]
        have hre : ((∑ a, θ k a * μ_cond k ω (u k a) : ℝ) * Complex.I -
            ((∑ a, ∑ b, θ k a * K_cond k ω (u k a) (u k b) * θ k b : ℝ) : ℂ) / 2).re =
            -((∑ a, ∑ b, θ k a * K_cond k ω (u k a) (u k b) * θ k b) / 2) := by
          simp [Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re]
        rw [hre, Real.exp_le_one_iff, neg_nonpos]
        refine div_nonneg ?_ zero_le_two
        have hpsd := (h.isCovarianceKernel ω k).posSemidef_kernelGramMatrix (u k)
        have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (θ k)
        simpa [dotProduct, Matrix.mulVec, kernelGramMatrix_apply, Finset.mul_sum,
          mul_assoc] using hquad
      · rw [Complex.norm_exp]
        have hre : (((∑ a, θ k₀ a * (μ_cond k₀ ω (u k₀ a) -
              (K_cond k₀ ω (u k₀ a) (Z ω) / K_cond k₀ ω (Z ω) (Z ω)) *
                μ_cond k₀ ω (Z ω))) : ℝ) * Complex.I -
            ((∑ a, ∑ b, θ k₀ a *
              krigingUpdateCov (K_cond k₀ ω) (Z ω) (u k₀ a) (u k₀ b) * θ k₀ b : ℝ) : ℂ) / 2).re =
            -((∑ a, ∑ b, θ k₀ a *
              krigingUpdateCov (K_cond k₀ ω) (Z ω) (u k₀ a) (u k₀ b) * θ k₀ b) / 2) := by
          simp [Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re]
        rw [hre, Real.exp_le_one_iff, neg_nonpos]
        refine div_nonneg ?_ zero_le_two
        have hpsd := (isCovarianceKernel_krigingUpdateCov (h.isCovarianceKernel ω k₀)
          (Z ω)).posSemidef_kernelGramMatrix (u k₀)
        have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (θ k₀)
        simpa [dotProduct, Matrix.mulVec, kernelGramMatrix_apply, Finset.mul_sum,
          mul_assoc] using hquad
    let ν_obs : @Kernel Ω ℝ m _ := @Kernel.mk Ω ℝ m _
      (fun ω ↦ gaussianReal (μ_cond k₀ ω (Z ω)) (K_cond k₀ ω (Z ω) (Z ω)).toNNReal)
      (by
        let _ : MeasurableSpace Ω := m
        change Measurable (Function.uncurry gaussianReal ∘
          fun ω ↦ (μ_cond k₀ ω (Z ω), (K_cond k₀ ω (Z ω) (Z ω)).toNNReal))
        exact measurable_gaussianReal.comp
          (hμZ_m.prodMk (measurable_real_toNNReal.comp hKZ_m)))
    have hν_obs_apply (ω : Ω) :
        ν_obs ω = gaussianReal (μ_cond k₀ ω (Z ω)) (K_cond k₀ ω (Z ω) (Z ω)).toNNReal := rfl
    have _ : @IsMarkovKernel Ω ℝ m _ ν_obs := ⟨fun ω ↦ by rw [hν_obs_apply]; infer_instance⟩
    have hcf_Y (ζ : ℝ) :
        P[fun ω ↦ Complex.exp ((Y ω * ζ : ℝ) * Complex.I) | m] =ᵐ[P]
          fun ω ↦ charFun (ν_obs ω) ζ := by
      have heval := h.eval_measurable k₀ hf_cont hμ_cont hK_cont hZ
        (κ := fun _ ↦ Empty) (fun _ ↦ Empty.elim) (fun _ ↦ Empty.elim) ζ
      have hmul : (fun ω ↦ Complex.exp ((Y ω * ζ : ℝ) * Complex.I)) =
          fun ω ↦ Complex.exp
            (((∑ k : α, ∑ a : Empty, Empty.elim a * f k (Empty.elim a) ω) +
              ζ * f k₀ (Z ω) ω : ℝ) * Complex.I) := by
        ext ω; simp [hY_eq ω, mul_comm]
      rw [hmul]
      refine heval.trans (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [hν_obs_apply, charFun_gaussianReal]
      simp only [Fintype.sum_empty, Finset.sum_const_zero, zero_add, mul_zero]
      have hp1 : (∏ x : α, if x = k₀ then (1 : ℂ) else
          Complex.exp ((0 : ℝ) * Complex.I - ((0 : ℝ) : ℂ) / 2)) = 1 := by simp
      have hnn : ((K_cond k₀ ω (Z ω) (Z ω)).toNNReal : ℝ) = K_cond k₀ ω (Z ω) (Z ω) :=
        Real.coe_toNNReal _ ((h.isCovarianceKernel ω k₀).diag_nonneg (Z ω))
      rw [hp1, one_mul, hnn]
      congr 1; push_cast; ring
    have hrhs_dis : ∫ ω in A ∩ Y ⁻¹' B, Ψ ω ∂P =
        ∫ ω in A, φ_m ω * (∫ y in B, Complex.exp ((γ ω * y : ℝ) * Complex.I) ∂(ν_obs ω)) ∂P := by
      simp_rw [hΨ_eq]
      exact stepObsFactor_disintegration h.le hY_meas ν_obs hcf_Y hφ_m_meas hφ_norm hγ_m hA hB
    have hlhs_dis : ∫ ω in A ∩ Y ⁻¹' B, Φ ω ∂P =
        ∫ ω in A, φ_m ω * (∫ y in B, Complex.exp ((γ ω * y : ℝ) * Complex.I) ∂(ν_obs ω)) ∂P := by
      let g₁ (x : EuclideanSpace ℝ (StepIdx n)) : ℂ :=
        if x (Sum.inr ()) ∈ B then
          Complex.exp ((∑ k, ∑ a, θ k a * x (Sum.inl ⟨k, a⟩) : ℝ) * Complex.I)
        else 0
      have hg₁_meas : Measurable g₁ := by
        have hB_in : MeasurableSet {x : EuclideanSpace ℝ (StepIdx n) | x (Sum.inr ()) ∈ B} :=
          hB.preimage (EuclideanSpace.proj (Sum.inr ())).continuous.measurable
        refine Measurable.ite hB_in ?_ measurable_const
        refine (Continuous.measurable (by fun_prop : Continuous fun r : ℝ ↦
          Complex.exp ((r : ℝ) * Complex.I))).comp ?_
        exact Finset.measurable_sum Finset.univ fun k _ ↦
          Finset.measurable_sum Finset.univ fun a _ ↦
            (EuclideanSpace.proj (ι := StepIdx n) (Sum.inl ⟨k, a⟩)).continuous.measurable.const_mul
              (θ k a)
      have hdis := map_restrict_eq_bind_of_condExp_charFun h.le hV_meas ν hcf_V hA
      have hν_meas : Measurable ν := ν.measurable.mono h.le le_rfl
      have hfin_map : IsFiniteMeasure (Measure.map V (P.restrict A)) := inferInstance
      have _ : IsFiniteMeasure ((P.restrict A).bind ν) := hdis ▸ hfin_map
      have hg₁_bind : Integrable g₁ ((P.restrict A).bind ν) :=
        Integrable.of_bound hg₁_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
          dsimp [g₁]; split_ifs
          · rw [Complex.norm_exp_ofReal_mul_I]
          · simp)
      have h1 : ∫ ω in A ∩ Y ⁻¹' B, Φ ω ∂P = ∫ ω in A, g₁ (V ω) ∂P := by
        rw [← setIntegral_indicator hB_mΩ]
        refine setIntegral_congr_fun hA_mΩ fun ω _ ↦ ?_
        by_cases hω : Y ω ∈ B <;> simp [Φ, g₁, V, hω, Set.indicator_of_mem, Set.indicator_of_notMem]
      rw [h1, ← integral_map hV_meas.restrict hg₁_meas.aestronglyMeasurable, hdis,
        Measure.integral_bind hν_meas.aemeasurable hg₁_bind]
      refine setIntegral_congr_fun hA_mΩ fun ω _ ↦ ?_
      rw [hν_apply, stepCondKernel_integral_eq ω (h.isCovarianceKernel ω) k₀ Z n u θ hB,
        hν_obs_apply, integral_const_mul]
    rw [hlhs_dis, hrhs_dis]
  symm
  refine @MeasurableSpace.induction_on_inter Ω m'
    (fun s _ ↦ ∫ ω in s, Φ ω ∂P = ∫ ω in s, Ψ ω ∂P) _
    (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet m
      (MeasurableSpace.comap Y inferInstance))
    (MeasurableSpace.isPiSystem_inter_measurableSet m
      (MeasurableSpace.comap Y inferInstance))
    (by simp) (fun s hs ↦ ?_) (fun s hs hrec ↦ ?_) (fun F hdisj hFm hrec ↦ ?_) E hE
  · rcases hs with ⟨A, B_pre, hA, hB_pre, rfl⟩
    obtain ⟨B, hB, rfl⟩ := hB_pre
    exact h_rect A hA B hB
  · have hs_mΩ : MeasurableSet s := hm' s hs
    have huniv_rec : ∫ ω in Set.univ, Φ ω ∂P = ∫ ω in Set.univ, Ψ ω ∂P := by
      simpa using h_rect Set.univ MeasurableSet.univ Set.univ MeasurableSet.univ
    calc
      ∫ ω in sᶜ, Φ ω ∂P = ∫ ω, Φ ω ∂P - ∫ ω in s, Φ ω ∂P := setIntegral_compl hs_mΩ hΦ_int
      _ = ∫ ω, Ψ ω ∂P - ∫ ω in s, Ψ ω ∂P := by
          rw [← setIntegral_univ, ← setIntegral_univ (f := Ψ), huniv_rec, hrec]
      _ = ∫ ω in sᶜ, Ψ ω ∂P := (setIntegral_compl hs_mΩ hΨ_int).symm
  · have hFm_mΩ (i : ℕ) : MeasurableSet (F i) := hm' (F i) (hFm i)
    rw [integral_iUnion hFm_mΩ hdisj hΦ_int.integrableOn,
      integral_iUnion hFm_mΩ hdisj hΨ_int.integrableOn]
    congr 1; ext i; exact hrec i

/-- Expanded arithmetic-formula variant of `IsCondIndepGaussianFamily.snoc_obs`. -/
theorem snoc_obs_formula {α Ω : Type*} [Fintype α] [DecidableEq α] {T : α → Type*}
    {mΩ m : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsFiniteMeasure P]
    {f : ∀ k : α, T k → Ω → ℝ} {μ_cond : ∀ k : α, Ω → T k → ℝ}
    {K_cond : ∀ k : α, Ω → T k → T k → ℝ}
    (h : IsCondIndepGaussianFamily m f μ_cond K_cond P)
    (k₀ : α) [PseudoMetricSpace (T k₀)] [SecondCountableTopology (T k₀)]
    [MeasurableSpace (T k₀)] [BorelSpace (T k₀)]
    (hf_cont : ∀ ω, Continuous (f k₀ · ω))
    (hμ_cont : ∀ ω, Continuous (μ_cond k₀ ω))
    (hK_cont : ∀ ω, Continuous (Function.uncurry (K_cond k₀ ω)))
    {Z : Ω → T k₀} (hZ : Measurable[m] Z)
    {Y : Ω → ℝ} (hY_eq : ∀ ω, Y ω = f k₀ (Z ω) ω) (hY_meas : Measurable[mΩ] Y) :
    let m' : MeasurableSpace Ω := m ⊔ MeasurableSpace.comap Y inferInstance
    let μ_next : ∀ k : α, Ω → T k → ℝ := fun k ω s ↦
      if hk : k = k₀ then
        μ_cond k₀ ω (hk ▸ s) +
          (K_cond k₀ ω (hk ▸ s) (Z ω) / K_cond k₀ ω (Z ω) (Z ω)) * (Y ω - μ_cond k₀ ω (Z ω))
      else μ_cond k ω s
    let K_next : ∀ k : α, Ω → T k → T k → ℝ := fun k ω s t ↦
      if hk : k = k₀ then
        K_cond k₀ ω (hk ▸ s) (hk ▸ t) -
          (K_cond k₀ ω (hk ▸ s) (Z ω) * K_cond k₀ ω (Z ω) (hk ▸ t)) / K_cond k₀ ω (Z ω) (Z ω)
      else K_cond k ω s t
    IsCondIndepGaussianFamily m' f μ_next K_next P :=
  h.snoc_obs k₀ hf_cont hμ_cont hK_cont hZ hY_eq hY_meas

end IsCondIndepGaussianFamily

end SnocObs

end ProbabilityTheory
