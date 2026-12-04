module

public import PaperLib.MeasureTheory.OptimalTransport.FiniteBoundedLipschitz
public import PaperLib.Probability.Diffusion.EllipticDispersalOperator
public import PaperLib.Probability.Diffusion.MartingaleProblem
public import PaperLib.Probability.ParabolicSPDE.SuperprocessProblem
public import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Locally Regulated Spatial Branching Populations and Macroscopic Limits

Analytic function classes, kernel-convolved density-dependent dispersal/reproduction/death
operators, model regularity assumptions, and microscopic/macroscopic martingale-problem and
weak nonlocal PDE solution predicates for locally regulated spatial branching populations on
$\mathbb{R}^d$:

1. **Function regularity and coercive growth**: `IsBoundedSmooth`, `HasBoundedFirstSecondDerivs`,
   `HasBoundedFirstSecondDerivsOnNonneg`, `HasDirectionalDerivBounds`, `IsBoundedC2WithDerivs`,
   `HasCoerciveGrowth`, and `IsBoundedSmoothOnePoint`.
2. **Density-dependent model operators**: `kernelDensityEval`, `effectiveDeathRate`,
   `dispersalWeightedJumpOp`, `populationDriftIntegrand`, `populationPreQuadVarIntegrand`,
   `limitingPopulationDriftIntegrand`, and `limitingPopulationQuadVarIntegrand`.
3. **Standing assumptions and solution predicates**: `IsNonnegIntegrableKernel`,
   `IsHolderBoundedDispersal`, `IsLocallyLipschitzBoundedAbove`, `IsBoundedC2Reproduction`,
   `SatisfiesWeightedJumpBound`, `HasNonnegEffectiveDeath`, `IsPopulationMartingaleSolution`,
   `IsLimitingPopulationMartingaleSolution`, and `IsWeakNonlocalPDESolution`, with witnesses.
-/

public section

open MeasureTheory Set Filter Topology Matrix InnerProductSpace Laplacian TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Function Regularity and Coercive Growth Predicates -/

section FunctionRegularity

/-- Smooth observable $f \in C^\infty_b(\mathbb{R}^d)$ with uniformly bounded iterated Fréchet
derivatives of every order $n \in \mathbb{N}$. -/
def IsBoundedSmooth {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧
    ∀ n : ℕ, ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ n f x‖ ≤ M

/-- Function-level definitional equality for `ProbabilityTheory.IsBoundedSmooth`. -/
theorem isBoundedSmooth_def {d : ℕ} :
    (IsBoundedSmooth : (EuclideanSpace ℝ (Fin d) → ℝ) → Prop) =
      fun f ↦ ContDiff ℝ (⊤ : ℕ∞) f ∧
        ∀ n : ℕ, ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ n f x‖ ≤ M := by
  rfl

/-- Logical characterization of `ProbabilityTheory.IsBoundedSmooth`. -/
@[simp, grind =]
theorem isBoundedSmooth_iff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsBoundedSmooth f ↔ ContDiff ℝ (⊤ : ℕ∞) f ∧
      ∀ n : ℕ, ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ n f x‖ ≤ M := by rfl

/-- Every `IsBoundedSmooth` observable is $C^\infty$ on $\mathbb{R}^d$. -/
theorem IsBoundedSmooth.contDiff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsBoundedSmooth f) : ContDiff ℝ (⊤ : ℕ∞) f := hf.1

/-- Every `IsBoundedSmooth` observable belongs to $C^2_b(\mathbb{R}^d)$. -/
theorem IsBoundedSmooth.isBoundedC2 {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsBoundedSmooth f) : IsBoundedC2 f := by
  refine ⟨hf.1.of_le (by norm_num), ?_, ?_, ?_⟩
  · rcases hf.2 0 with ⟨M₀, hM₀⟩
    exact ⟨M₀, fun x ↦ by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hM₀ x⟩
  · rcases hf.2 1 with ⟨M₁, hM₁⟩
    exact ⟨M₁, fun x ↦ by simpa [norm_iteratedFDeriv_one] using hM₁ x⟩
  · rcases hf.2 2 with ⟨M₂, hM₂⟩
    refine ⟨(d : ℝ) * M₂, fun x ↦ ?_⟩
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b) x,
      ← Real.norm_eq_abs]
    refine (norm_sum_le Finset.univ _).trans <|
      (Finset.sum_le_sum (g := fun _ ↦ M₂) fun i _ ↦ ?_).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    have hle := (iteratedFDeriv ℝ 2 f x).le_opNorm ![b i, b i]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      b.orthonormal.norm_eq_one, mul_one] at hle
    exact hle.trans (hM₂ x)

/-- Every constant function on $\mathbb{R}^d$ is `IsBoundedSmooth`. -/
theorem isBoundedSmooth_const {d : ℕ} (c : ℝ) :
    IsBoundedSmooth (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) := by
  refine ⟨contDiff_const, fun n ↦ ⟨|c|, fun x ↦ ?_⟩⟩
  cases n with
  | zero => simp [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  | succ m => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]

/-- The zero function on $\mathbb{R}^d$ is `IsBoundedSmooth`. -/
theorem isBoundedSmooth_zero (d : ℕ) :
    IsBoundedSmooth (0 : EuclideanSpace ℝ (Fin d) → ℝ) := isBoundedSmooth_const 0

/-- Negative witness: $x \mapsto \|x\|^2$ on $\mathbb{R}^1$ is not `IsBoundedSmooth`. -/
theorem not_isBoundedSmooth_norm_sq :
    ¬ IsBoundedSmooth (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) :=
  fun hf ↦ not_isBoundedC2_norm_sq hf.isBoundedC2

/-- Space-parameter $C^2$ regularity with uniformly bounded first and second Fréchet
derivatives on $\mathbb{R}^d \times \mathbb{R}$. -/
def HasBoundedFirstSecondDerivs {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ (∃ M : ℝ, ∀ p, ‖fderiv ℝ φ p‖ ≤ M) ∧
    (∃ M : ℝ, ∀ p, ‖iteratedFDeriv ℝ 2 φ p‖ ≤ M)

/-- Function-level definitional equality for `ProbabilityTheory.HasBoundedFirstSecondDerivs`. -/
theorem hasBoundedFirstSecondDerivs_def {d : ℕ} :
    (HasBoundedFirstSecondDerivs : (EuclideanSpace ℝ (Fin d) × ℝ → ℝ) → Prop) =
      fun φ ↦ ContDiff ℝ 2 φ ∧ (∃ M : ℝ, ∀ p, ‖fderiv ℝ φ p‖ ≤ M) ∧
        (∃ M : ℝ, ∀ p, ‖iteratedFDeriv ℝ 2 φ p‖ ≤ M) := by rfl

/-- Logical characterization of `ProbabilityTheory.HasBoundedFirstSecondDerivs`. -/
@[simp, grind =]
theorem hasBoundedFirstSecondDerivs_iff {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    HasBoundedFirstSecondDerivs φ ↔ ContDiff ℝ 2 φ ∧
      (∃ M : ℝ, ∀ p, ‖fderiv ℝ φ p‖ ≤ M) ∧
      (∃ M : ℝ, ∀ p, ‖iteratedFDeriv ℝ 2 φ p‖ ≤ M) := by rfl

/-- Every constant function on $\mathbb{R}^d \times \mathbb{R}$ satisfies
`HasBoundedFirstSecondDerivs`. -/
theorem hasBoundedFirstSecondDerivs_const {d : ℕ} (c : ℝ) :
    HasBoundedFirstSecondDerivs (fun _ : EuclideanSpace ℝ (Fin d) × ℝ ↦ c) :=
  ⟨contDiff_const, ⟨0, fun _ ↦ by simp⟩,
    ⟨0, fun _ ↦ by simp [iteratedFDeriv_const_of_ne]⟩⟩

/-- Negative witness: $(x, m) \mapsto \|x\|^2$ on $\mathbb{R}^1 \times \mathbb{R}$ does not
satisfy `HasBoundedFirstSecondDerivs`. -/
theorem not_hasBoundedFirstSecondDerivs_fst_sq :
    ¬ HasBoundedFirstSecondDerivs (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ ‖p.1‖ ^ 2) := by
  rintro ⟨_, ⟨M, hM⟩, _⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let p : EuclideanSpace ℝ (Fin 1) × ℝ := ((max M 0 + 1) • e₀, 0)
  let v : EuclideanSpace ℝ (Fin 1) × ℝ := (e₀, 0)
  have hf : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ ‖q.1‖ ^ 2)
      ((2 • innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) ℝ)) p :=
    (hasStrictFDerivAt_norm_sq p.1).hasFDerivAt.comp p hasFDerivAt_fst
  have hle := ContinuousLinearMap.le_opNorm
    (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ ‖q.1‖ ^ 2) p) v
  have hv : ‖v‖ = 1 := by simp [v, Prod.norm_def, he₀]
  have hfv : (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ ‖q.1‖ ^ 2) p) v =
      2 * (max M 0 + 1) := by
    rw [hf.fderiv, ContinuousLinearMap.comp_apply]
    change (2 • innerSL ℝ p.1) e₀ = 2 * (max M 0 + 1)
    rw [smul_apply]
    simp [p, he₀]; ring
  rw [hfv, hv, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)] at hle
  linarith [hM p, le_max_left M 0, le_max_right M 0]

/-- Space-parameter $C^2$ regularity with uniformly bounded first and second Fréchet
derivatives on the nonnegative density half-space $\mathbb{R}^d \times \mathbb{R}_{\ge 0}$. -/
def HasBoundedFirstSecondDerivsOnNonneg {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 φ (Set.univ ×ˢ Set.Ici (0 : ℝ)) ∧
    (∃ M : ℝ, ∀ p ∈ Set.univ ×ˢ Set.Ici (0 : ℝ),
      ‖fderivWithin ℝ φ (Set.univ ×ˢ Set.Ici (0 : ℝ)) p‖ ≤ M) ∧
    (∃ M : ℝ, ∀ p ∈ Set.univ ×ˢ Set.Ici (0 : ℝ),
      ‖iteratedFDerivWithin ℝ 2 φ (Set.univ ×ˢ Set.Ici (0 : ℝ)) p‖ ≤ M)

/-- Function-level definitional equality for
`ProbabilityTheory.HasBoundedFirstSecondDerivsOnNonneg`. -/
theorem hasBoundedFirstSecondDerivsOnNonneg_def {d : ℕ} :
    (HasBoundedFirstSecondDerivsOnNonneg : (EuclideanSpace ℝ (Fin d) × ℝ → ℝ) → Prop) =
      fun φ ↦ ContDiffOn ℝ 2 φ (Set.univ ×ˢ Set.Ici (0 : ℝ)) ∧
        (∃ M : ℝ, ∀ p ∈ Set.univ ×ˢ Set.Ici (0 : ℝ),
          ‖fderivWithin ℝ φ (Set.univ ×ˢ Set.Ici (0 : ℝ)) p‖ ≤ M) ∧
        (∃ M : ℝ, ∀ p ∈ Set.univ ×ˢ Set.Ici (0 : ℝ),
          ‖iteratedFDerivWithin ℝ 2 φ (Set.univ ×ˢ Set.Ici (0 : ℝ)) p‖ ≤ M) := by rfl

/-- Logical characterization of `ProbabilityTheory.HasBoundedFirstSecondDerivsOnNonneg`. -/
@[simp, grind =]
theorem hasBoundedFirstSecondDerivsOnNonneg_iff {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    HasBoundedFirstSecondDerivsOnNonneg φ ↔
      ContDiffOn ℝ 2 φ (Set.univ ×ˢ Set.Ici (0 : ℝ)) ∧
        (∃ M : ℝ, ∀ p ∈ Set.univ ×ˢ Set.Ici (0 : ℝ),
          ‖fderivWithin ℝ φ (Set.univ ×ˢ Set.Ici (0 : ℝ)) p‖ ≤ M) ∧
        (∃ M : ℝ, ∀ p ∈ Set.univ ×ˢ Set.Ici (0 : ℝ),
          ‖iteratedFDerivWithin ℝ 2 φ (Set.univ ×ˢ Set.Ici (0 : ℝ)) p‖ ≤ M) := by rfl

/-- Every constant function on $\mathbb{R}^d \times \mathbb{R}$ satisfies
`HasBoundedFirstSecondDerivsOnNonneg`. -/
theorem hasBoundedFirstSecondDerivsOnNonneg_const {d : ℕ} (c : ℝ) :
    HasBoundedFirstSecondDerivsOnNonneg (fun _ : EuclideanSpace ℝ (Fin d) × ℝ ↦ c) :=
  ⟨contDiffOn_const, ⟨0, fun _ _ ↦ by simp⟩,
    ⟨0, fun _ _ ↦ by simp [iteratedFDerivWithin_const_of_ne]⟩⟩

/-- One-sided first- and second-order directional derivative bounds along unit vectors
$\|z\| = 1$ on $\mathbb{R}^d$. -/
def HasDirectionalDerivBounds {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (M₁ M₂ : ℝ) : Prop :=
  (∀ x (z : EuclideanSpace ℝ (Fin d)), ‖z‖ = 1 → ∑ i : Fin d, z i * euclidPartial i f x ≤ M₁) ∧
    (∀ x (z : EuclideanSpace ℝ (Fin d)), ‖z‖ = 1 →
      ∑ i : Fin d, ∑ j : Fin d, z i * z j * euclidPartial i (euclidPartial j f) x ≤ M₂)

/-- Function-level definitional equality for `ProbabilityTheory.HasDirectionalDerivBounds`. -/
theorem hasDirectionalDerivBounds_def {d : ℕ} :
    (HasDirectionalDerivBounds : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ → ℝ → Prop) =
      fun f M₁ M₂ ↦
        (∀ x (z : EuclideanSpace ℝ (Fin d)), ‖z‖ = 1 →
          ∑ i : Fin d, z i * euclidPartial i f x ≤ M₁) ∧
        (∀ x (z : EuclideanSpace ℝ (Fin d)), ‖z‖ = 1 →
          ∑ i : Fin d, ∑ j : Fin d, z i * z j * euclidPartial i (euclidPartial j f) x ≤ M₂) := by
  rfl

/-- Logical characterization of `ProbabilityTheory.HasDirectionalDerivBounds`. -/
@[simp, grind =]
theorem hasDirectionalDerivBounds_iff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (M₁ M₂ : ℝ) :
    HasDirectionalDerivBounds f M₁ M₂ ↔
      (∀ x (z : EuclideanSpace ℝ (Fin d)), ‖z‖ = 1 →
        ∑ i : Fin d, z i * euclidPartial i f x ≤ M₁) ∧
      (∀ x (z : EuclideanSpace ℝ (Fin d)), ‖z‖ = 1 →
        ∑ i : Fin d, ∑ j : Fin d, z i * z j * euclidPartial i (euclidPartial j f) x ≤ M₂) := by
  rfl

/-- Every constant function on $\mathbb{R}^d$ satisfies `HasDirectionalDerivBounds` with
constants $(0, 0)$. -/
theorem hasDirectionalDerivBounds_const_zero {d : ℕ} (c : ℝ) :
    HasDirectionalDerivBounds (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) 0 0 := by
  have h1 : ∀ j : Fin d, euclidPartial j (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = 0 :=
    fun j ↦ funext fun x ↦ euclidPartial_const j c x
  refine ⟨fun x z _ ↦ by simp, fun x z _ ↦ by simp [h1]⟩

/-- Twice continuously differentiable functions on $\mathbb{R}^d$ possessing finite first- and
second-order directional derivative bounds. -/
def IsBoundedC2WithDerivs {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ (∃ M₁ M₂ : ℝ, HasDirectionalDerivBounds f M₁ M₂)

/-- Function-level definitional equality for `ProbabilityTheory.IsBoundedC2WithDerivs`. -/
theorem isBoundedC2WithDerivs_def {d : ℕ} :
    (IsBoundedC2WithDerivs : (EuclideanSpace ℝ (Fin d) → ℝ) → Prop) =
      fun f ↦ ContDiff ℝ 2 f ∧ (∃ M₁ M₂ : ℝ, HasDirectionalDerivBounds f M₁ M₂) := by rfl

/-- Logical characterization of `ProbabilityTheory.IsBoundedC2WithDerivs`. -/
@[simp, grind =]
theorem isBoundedC2WithDerivs_iff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsBoundedC2WithDerivs f ↔
      ContDiff ℝ 2 f ∧ (∃ M₁ M₂ : ℝ, HasDirectionalDerivBounds f M₁ M₂) := by rfl

/-- Every `IsBoundedSmooth` observable satisfies `IsBoundedC2WithDerivs`. -/
theorem IsBoundedSmooth.isBoundedC2WithDerivs {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsBoundedSmooth f) : IsBoundedC2WithDerivs f := by
  rcases hf.2 1 with ⟨B₁, hB₁⟩
  rcases hf.2 2 with ⟨B₂, hB₂⟩
  have hfd_diff : Differentiable ℝ (fderiv ℝ f) :=
    (hf.1.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))).differentiable
      one_ne_zero
  refine ⟨hf.1.of_le (by norm_num), (d : ℝ) * B₁, (d : ℝ) * ((d : ℝ) * B₂), ?_, ?_⟩
  · intro x z hz
    have hterm : ∀ i : Fin d, z i * euclidPartial i f x ≤ B₁ := fun i ↦ by
      have hzi : |z i| ≤ 1 := by simpa [hz, Real.norm_eq_abs] using PiLp.norm_apply_le z i
      have hpi : |euclidPartial i f x| ≤ B₁ := by
        rw [euclidPartial_apply, ← Real.norm_eq_abs]
        simpa [PiLp.norm_single, norm_iteratedFDeriv_one] using
          (ContinuousLinearMap.le_opNorm (fderiv ℝ f x) (EuclideanSpace.single i 1)).trans
            (mul_le_mul_of_nonneg_right (by simpa [norm_iteratedFDeriv_one] using hB₁ x)
              (norm_nonneg _))
      exact (le_abs_self _).trans <| (abs_mul _ _).le.trans <|
        (mul_le_mul hzi hpi (abs_nonneg _) zero_le_one).trans (by simp)
    exact (Finset.sum_le_sum (g := fun _ ↦ B₁) fun i _ ↦ hterm i).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])
  · intro x z hz
    have hterm : ∀ i j : Fin d, z i * z j * euclidPartial i (euclidPartial j f) x ≤ B₂ := by
      intro i j
      have hzi : |z i| ≤ 1 := by simpa [hz, Real.norm_eq_abs] using PiLp.norm_apply_le z i
      have hzj : |z j| ≤ 1 := by simpa [hz, Real.norm_eq_abs] using PiLp.norm_apply_le z j
      have hpij : |euclidPartial i (euclidPartial j f) x| ≤ B₂ := by
        have heq : euclidPartial i (euclidPartial j f) x =
            iteratedFDeriv ℝ 2 f x
              ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
          rw [iteratedFDeriv_two_apply, euclidPartial_apply, euclidPartial_def j f,
            fderiv_clm_apply (hfd_diff x) (differentiableAt_const _)]
          simp
        rw [heq, ← Real.norm_eq_abs]
        have hle := (iteratedFDeriv ℝ 2 f x).le_opNorm
          ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          PiLp.norm_single, norm_one, mul_one] at hle
        exact hle.trans (hB₂ x)
      exact (le_abs_self _).trans <| by
        rw [abs_mul, abs_mul]
        exact (mul_le_mul (mul_le_mul hzi hzj (abs_nonneg _) zero_le_one) hpij
          (abs_nonneg _) (by positivity)).trans (by ring_nf; rfl)
    exact (Finset.sum_le_sum (g := fun _ ↦ (d : ℝ) * B₂) fun i _ ↦
      (Finset.sum_le_sum (g := fun _ ↦ B₂) fun j _ ↦ hterm i j).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])

/-- Every constant function on $\mathbb{R}^d$ satisfies `IsBoundedC2WithDerivs`. -/
theorem isBoundedC2WithDerivs_const {d : ℕ} (c : ℝ) :
    IsBoundedC2WithDerivs (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) :=
  (isBoundedSmooth_const c).isBoundedC2WithDerivs

/-- Negative witness: $x \mapsto \|x\|^2$ on $\mathbb{R}^1$ does not satisfy
`IsBoundedC2WithDerivs`. -/
theorem not_isBoundedC2WithDerivs_norm_sq :
    ¬ IsBoundedC2WithDerivs (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) := by
  rintro ⟨_, M₁, _, h₁, _⟩
  let z : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hz : ‖z‖ = 1 := by simp [z, PiLp.norm_single]
  let x : EuclideanSpace ℝ (Fin 1) := (max M₁ 0 + 1) • z
  have hle := h₁ x z hz
  simp_rw [euclidPartial_apply, (hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv] at hle
  simp [x, z, hz] at hle
  linarith [le_max_left M₁ 0, le_max_right M₁ 0]

/-- Coercive growth predicate for a nonnegative Lyapunov function
$f_0 : \mathbb{R}^d \to \mathbb{R}$ tending to $+\infty$ along the cocompact filter. -/
def HasCoerciveGrowth {d : ℕ} (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x, 0 ≤ f₀ x) ∧ Tendsto f₀ (cocompact (EuclideanSpace ℝ (Fin d))) atTop

/-- Function-level definitional equality for `ProbabilityTheory.HasCoerciveGrowth`. -/
theorem hasCoerciveGrowth_def {d : ℕ} :
    (HasCoerciveGrowth : (EuclideanSpace ℝ (Fin d) → ℝ) → Prop) =
      fun f₀ ↦ (∀ x, 0 ≤ f₀ x) ∧ Tendsto f₀ (cocompact (EuclideanSpace ℝ (Fin d))) atTop := by
  rfl

/-- Logical characterization of `ProbabilityTheory.HasCoerciveGrowth`. -/
@[simp, grind =]
theorem hasCoerciveGrowth_iff {d : ℕ} (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasCoerciveGrowth f₀ ↔
      (∀ x, 0 ≤ f₀ x) ∧ Tendsto f₀ (cocompact (EuclideanSpace ℝ (Fin d))) atTop := by rfl

/-- Positive witness: $x \mapsto \|x\|^2$ has `HasCoerciveGrowth` on $\mathbb{R}^d$. -/
theorem hasCoerciveGrowth_norm_sq (d : ℕ) :
    HasCoerciveGrowth (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) :=
  ⟨fun x ↦ sq_nonneg ‖x‖,
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_norm_cocompact_atTop⟩

/-- Negative witness: for $d \ge 1$, no constant function on $\mathbb{R}^d$ has
`HasCoerciveGrowth`. -/
theorem not_hasCoerciveGrowth_const {d : ℕ} (hd : 0 < d) (c : ℝ) :
    ¬ HasCoerciveGrowth (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) := by
  rintro ⟨_, hlim⟩
  have hnc : NoncompactSpace (EuclideanSpace ℝ (Fin d)) := ⟨fun hcomp ↦ by
    obtain ⟨R, hR⟩ := hcomp.isBounded.exists_norm_le
    have hx := hR ((|R| + 1) • EuclideanSpace.single ⟨0, hd⟩ 1) (Set.mem_univ _)
    simp [norm_smul, PiLp.norm_single, abs_of_pos (by positivity : 0 < |R| + 1)] at hx
    linarith [le_abs_self R]⟩
  obtain ⟨_, hlt⟩ := (hlim.eventually (eventually_gt_atTop c)).exists
  exact lt_irrefl c hlt

/-- Continuous observable on $\mathrm{OnePoint}(\mathbb{R}^d)$ whose restriction to
$\mathbb{R}^d$ is `IsBoundedSmooth`. -/
def IsBoundedSmoothOnePoint {d : ℕ}
    (f : OnePoint (EuclideanSpace ℝ (Fin d)) → ℝ) : Prop :=
  Continuous f ∧
    IsBoundedSmooth
      (fun x : EuclideanSpace ℝ (Fin d) ↦ f (x : OnePoint (EuclideanSpace ℝ (Fin d))))

/-- Function-level definitional equality for `ProbabilityTheory.IsBoundedSmoothOnePoint`. -/
theorem isBoundedSmoothOnePoint_def {d : ℕ} :
    (IsBoundedSmoothOnePoint : (OnePoint (EuclideanSpace ℝ (Fin d)) → ℝ) → Prop) =
      fun f ↦ Continuous f ∧
        IsBoundedSmooth
          (fun x : EuclideanSpace ℝ (Fin d) ↦ f (x : OnePoint (EuclideanSpace ℝ (Fin d)))) := by
  rfl

/-- Logical characterization of `ProbabilityTheory.IsBoundedSmoothOnePoint`. -/
@[simp, grind =]
theorem isBoundedSmoothOnePoint_iff {d : ℕ}
    (f : OnePoint (EuclideanSpace ℝ (Fin d)) → ℝ) :
    IsBoundedSmoothOnePoint f ↔
      Continuous f ∧
        IsBoundedSmooth
          (fun x : EuclideanSpace ℝ (Fin d) ↦ f (x : OnePoint (EuclideanSpace ℝ (Fin d)))) := by
  rfl

/-- Every `IsBoundedSmoothOnePoint` observable is uniformly bounded on
$\mathrm{OnePoint}(\mathbb{R}^d)$ by compactness. -/
theorem IsBoundedSmoothOnePoint.exists_bound {d : ℕ}
    {f : OnePoint (EuclideanSpace ℝ (Fin d)) → ℝ} (hf : IsBoundedSmoothOnePoint f) :
    ∃ M : ℝ, ∀ p, |f p| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.1.continuousOn
  exact ⟨M, fun p ↦ by simpa [Real.norm_eq_abs] using hM p (Set.mem_univ p)⟩

/-- Every constant function on $\mathrm{OnePoint}(\mathbb{R}^d)$ satisfies
`IsBoundedSmoothOnePoint`. -/
theorem isBoundedSmoothOnePoint_const {d : ℕ} (c : ℝ) :
    IsBoundedSmoothOnePoint (fun _ : OnePoint (EuclideanSpace ℝ (Fin d)) ↦ c) :=
  ⟨continuous_const, isBoundedSmooth_const c⟩

/-- Negative witness: $x \mapsto \sin(x_0)$ extended by $0$ at $\infty$ is not continuous at
$\infty$ and hence fails `IsBoundedSmoothOnePoint` on $\mathrm{OnePoint}(\mathbb{R}^1)$. -/
theorem not_isBoundedSmoothOnePoint_oscillating :
    ¬ IsBoundedSmoothOnePoint
      (fun p : OnePoint (EuclideanSpace ℝ (Fin 1)) ↦
        Option.elim p 0 (fun x ↦ Real.sin (x 0))) := by
  intro hf
  obtain ⟨t, _, ht_comp, ht_map⟩ := OnePoint.continuousAt_infty.mp hf.1.continuousAt
    (Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 zero_lt_one)
  obtain ⟨R, hR⟩ := ht_comp.isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt (|R| / Real.pi)
  let c : ℝ := (2 * (n : ℝ) + 1 / 2) * Real.pi
  let x : EuclideanSpace ℝ (Fin 1) := c • EuclideanSpace.single 0 1
  have hx_not_mem : x ∉ t := fun hxt ↦ by
    have h1 : ‖x‖ ≤ R := hR x hxt
    have h2 : |R| < (n : ℝ) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hn
    have h3 : (n : ℝ) * Real.pi < ‖x‖ := by
      have hpos : 0 < ((n : ℝ) + 1 / 2) * Real.pi := mul_pos (by positivity) Real.pi_pos
      rw [show ‖x‖ = c by
        simp [x, norm_smul, PiLp.norm_single, abs_of_pos (by positivity : 0 < c)]]
      dsimp [c]; linarith
    linarith [le_abs_self R]
  have hball := ht_map hx_not_mem
  have hsin : Real.sin (x 0) = 1 := by
    rw [show x 0 = Real.pi / 2 + (n : ℝ) * (2 * Real.pi) by simp [x, c]; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  change |Real.sin (x 0) - 0| < 1 at hball
  rw [hsin, sub_zero, abs_one] at hball
  exact lt_irrefl 1 hball

end FunctionRegularity

/-! ### 2. Density-Dependent Model Operators -/

/-- Density-dependent rate evaluation $\varphi(x, (\rho * \eta)(x))$ via
`ProbabilityTheory.measureKernelConv`. -/
noncomputable def kernelDensityEval {d : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (η : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  φ x (measureKernelConv ρ η x)

/-- Effective death rate $r(x, \rho_r * \eta(x)) \gamma(x, \rho_\gamma * \eta(x)) -
\theta^{-1} F(x, \rho_F * \eta(x))$. -/
noncomputable def effectiveDeathRate {d : ℕ} (r γ F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (ρ_r ρ_γ ρ_F : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ)
    (η : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  kernelDensityEval ρ_r r η x * kernelDensityEval ρ_γ γ η x -
    θ⁻¹ * kernelDensityEval ρ_F F η x

/-- Dispersal-weighted Gaussian pure-jump generator acting on
$z \mapsto f(z) r(z, \rho_r * \eta(z))$. -/
noncomputable def dispersalWeightedJumpOp {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (r : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ρ_r : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gaussianJumpOp b C θ (fun z ↦ f z * kernelDensityEval ρ_r r η z) x

/-- Microscopic $(N, \theta)$ population drift integrand
$\gamma(x, \rho_\gamma * \eta(x)) J_\theta(f \, r(\cdot, \rho_r * \eta))(x) +
f(x) F(x, \rho_F * \eta(x))$. -/
noncomputable def populationDriftIntegrand {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (r γ F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ρ_r ρ_γ ρ_F : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dispersalWeightedJumpOp b C r ρ_r θ f η x * kernelDensityEval ρ_γ γ η x +
    f x * kernelDensityEval ρ_F F η x

/-- Microscopic $(N, \theta)$ pre-quadratic-variation integrand paired against $\eta_s$ in
$\langle M^f \rangle_t$. -/
noncomputable def populationPreQuadVarIntegrand {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (r γ F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ρ_r ρ_γ ρ_F : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ N : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (θ / N) * (kernelDensityEval ρ_γ γ η x *
    (∫ z, (f z) ^ 2 * kernelDensityEval ρ_r r η z ∂(gaussianDispersalKernel b C θ x)) +
    effectiveDeathRate r γ F ρ_r ρ_γ ρ_F θ η x * (f x) ^ 2)

/-- Macroscopic limiting drift integrand $\gamma(x, \rho_\gamma * \eta(x))
L_{b, C}(f \, r(\cdot, \rho_r * \eta))(x) + f(x) F(x, \rho_F * \eta(x))$ as
$\theta \to \infty$. -/
noncomputable def limitingPopulationDriftIntegrand {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (r γ F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ρ_r ρ_γ ρ_F : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  kernelDensityEval ρ_γ γ η x *
    ellipticDispersalOp b C (fun z ↦ f z * kernelDensityEval ρ_r r η z) x +
    f x * kernelDensityEval ρ_F F η x

/-- Macroscopic limiting quadratic-variation integrand $2 \alpha \gamma(x, \rho_\gamma * \eta(x))
r(x, \rho_r * \eta(x)) f(x)^2$ in the superprocess scaling $\theta / N \to \alpha \ge 0$. -/
noncomputable def limitingPopulationQuadVarIntegrand {d : ℕ}
    (r γ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ρ_r ρ_γ : EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  α * (2 * kernelDensityEval ρ_γ γ η x * kernelDensityEval ρ_r r η x * (f x) ^ 2)

section DensityOperatorAPI

variable {d : ℕ} (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
  (r γ F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ρ_r ρ_γ ρ_F : EuclideanSpace ℝ (Fin d) → ℝ)
  (θ N α : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : Measure (EuclideanSpace ℝ (Fin d)))

/-- Function-level definitional equality for `ProbabilityTheory.kernelDensityEval`. -/
theorem kernelDensityEval_def (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    kernelDensityEval ρ φ ν = fun x ↦ φ x (measureKernelConv ρ ν x) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.kernelDensityEval`. -/
@[simp, grind =]
theorem kernelDensityEval_apply (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    kernelDensityEval ρ φ ν x = φ x (measureKernelConv ρ ν x) := by rfl

/-- Evaluating a constant rate function via `ProbabilityTheory.kernelDensityEval`. -/
theorem kernelDensityEval_const_rate (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    kernelDensityEval ρ (fun _ _ ↦ c) ν x = c := by rfl

/-- Evaluating `ProbabilityTheory.kernelDensityEval` against the zero measure returns
$\varphi(x, 0)$. -/
theorem kernelDensityEval_zero_measure (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    kernelDensityEval ρ φ 0 x = φ x 0 := by simp [kernelDensityEval_apply]

/-- Function-level definitional equality for `ProbabilityTheory.effectiveDeathRate`. -/
theorem effectiveDeathRate_def :
    effectiveDeathRate r γ F ρ_r ρ_γ ρ_F θ η =
      fun x ↦ kernelDensityEval ρ_r r η x * kernelDensityEval ρ_γ γ η x -
        θ⁻¹ * kernelDensityEval ρ_F F η x := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.effectiveDeathRate`. -/
@[simp, grind =]
theorem effectiveDeathRate_apply (x : EuclideanSpace ℝ (Fin d)) :
    effectiveDeathRate r γ F ρ_r ρ_γ ρ_F θ η x =
      kernelDensityEval ρ_r r η x * kernelDensityEval ρ_γ γ η x -
        θ⁻¹ * kernelDensityEval ρ_F F η x := by rfl

/-- Function-level definitional equality for `ProbabilityTheory.dispersalWeightedJumpOp`. -/
theorem dispersalWeightedJumpOp_def :
    dispersalWeightedJumpOp b C r ρ_r θ f η =
      fun x ↦ gaussianJumpOp b C θ (fun z ↦ f z * kernelDensityEval ρ_r r η z) x := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.dispersalWeightedJumpOp`. -/
@[simp, grind =]
theorem dispersalWeightedJumpOp_apply (x : EuclideanSpace ℝ (Fin d)) :
    dispersalWeightedJumpOp b C r ρ_r θ f η x =
      gaussianJumpOp b C θ (fun z ↦ f z * kernelDensityEval ρ_r r η z) x := by rfl

/-- `ProbabilityTheory.dispersalWeightedJumpOp` annihilates the zero observable. -/
theorem dispersalWeightedJumpOp_zero_fun (x : EuclideanSpace ℝ (Fin d)) :
    dispersalWeightedJumpOp b C r ρ_r θ 0 η x = 0 := by
  simp [dispersalWeightedJumpOp_apply, gaussianJumpOp_apply]

/-- Function-level definitional equality for `ProbabilityTheory.populationDriftIntegrand`. -/
theorem populationDriftIntegrand_def :
    populationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F θ f η =
      fun x ↦ dispersalWeightedJumpOp b C r ρ_r θ f η x * kernelDensityEval ρ_γ γ η x +
        f x * kernelDensityEval ρ_F F η x := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.populationDriftIntegrand`. -/
@[simp, grind =]
theorem populationDriftIntegrand_apply (x : EuclideanSpace ℝ (Fin d)) :
    populationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F θ f η x =
      dispersalWeightedJumpOp b C r ρ_r θ f η x * kernelDensityEval ρ_γ γ η x +
        f x * kernelDensityEval ρ_F F η x := by rfl

/-- `ProbabilityTheory.populationDriftIntegrand` annihilates the zero observable. -/
theorem populationDriftIntegrand_zero_fun (x : EuclideanSpace ℝ (Fin d)) :
    populationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F θ 0 η x = 0 := by
  simp [populationDriftIntegrand_apply]

/-- Function-level definitional equality for
`ProbabilityTheory.populationPreQuadVarIntegrand`. -/
theorem populationPreQuadVarIntegrand_def :
    populationPreQuadVarIntegrand b C r γ F ρ_r ρ_γ ρ_F θ N f η =
      fun x ↦ (θ / N) * (kernelDensityEval ρ_γ γ η x *
        (∫ z, (f z) ^ 2 * kernelDensityEval ρ_r r η z ∂(gaussianDispersalKernel b C θ x)) +
        effectiveDeathRate r γ F ρ_r ρ_γ ρ_F θ η x * (f x) ^ 2) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.populationPreQuadVarIntegrand`. -/
@[simp, grind =]
theorem populationPreQuadVarIntegrand_apply (x : EuclideanSpace ℝ (Fin d)) :
    populationPreQuadVarIntegrand b C r γ F ρ_r ρ_γ ρ_F θ N f η x =
      (θ / N) * (kernelDensityEval ρ_γ γ η x *
        (∫ z, (f z) ^ 2 * kernelDensityEval ρ_r r η z ∂(gaussianDispersalKernel b C θ x)) +
        effectiveDeathRate r γ F ρ_r ρ_γ ρ_F θ η x * (f x) ^ 2) := by rfl

/-- `ProbabilityTheory.populationPreQuadVarIntegrand` annihilates the zero observable. -/
theorem populationPreQuadVarIntegrand_zero_fun (x : EuclideanSpace ℝ (Fin d)) :
    populationPreQuadVarIntegrand b C r γ F ρ_r ρ_γ ρ_F θ N 0 η x = 0 := by
  simp [populationPreQuadVarIntegrand_apply]

/-- Function-level definitional equality for
`ProbabilityTheory.limitingPopulationDriftIntegrand`. -/
theorem limitingPopulationDriftIntegrand_def :
    limitingPopulationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F f η =
      fun x ↦ kernelDensityEval ρ_γ γ η x *
        ellipticDispersalOp b C (fun z ↦ f z * kernelDensityEval ρ_r r η z) x +
        f x * kernelDensityEval ρ_F F η x := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.limitingPopulationDriftIntegrand`. -/
@[simp, grind =]
theorem limitingPopulationDriftIntegrand_apply (x : EuclideanSpace ℝ (Fin d)) :
    limitingPopulationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F f η x =
      kernelDensityEval ρ_γ γ η x *
        ellipticDispersalOp b C (fun z ↦ f z * kernelDensityEval ρ_r r η z) x +
        f x * kernelDensityEval ρ_F F η x := by rfl

/-- `ProbabilityTheory.limitingPopulationDriftIntegrand` annihilates the zero observable. -/
theorem limitingPopulationDriftIntegrand_zero_fun (x : EuclideanSpace ℝ (Fin d)) :
    limitingPopulationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F 0 η x = 0 := by
  have h1 : ∀ j : Fin d, euclidPartial j (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) = 0 :=
    fun j ↦ funext fun y ↦ euclidPartial_const j 0 y
  simp [limitingPopulationDriftIntegrand_apply, ellipticDispersalOp_apply, h1]

/-- Function-level definitional equality for
`ProbabilityTheory.limitingPopulationQuadVarIntegrand`. -/
theorem limitingPopulationQuadVarIntegrand_def :
    limitingPopulationQuadVarIntegrand r γ ρ_r ρ_γ α f η =
      fun x ↦ α * (2 * kernelDensityEval ρ_γ γ η x * kernelDensityEval ρ_r r η x * (f x) ^ 2) := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.limitingPopulationQuadVarIntegrand`. -/
@[simp, grind =]
theorem limitingPopulationQuadVarIntegrand_apply (x : EuclideanSpace ℝ (Fin d)) :
    limitingPopulationQuadVarIntegrand r γ ρ_r ρ_γ α f η x =
      α * (2 * kernelDensityEval ρ_γ γ η x * kernelDensityEval ρ_r r η x * (f x) ^ 2) := by rfl

/-- `ProbabilityTheory.limitingPopulationQuadVarIntegrand` annihilates the zero observable. -/
theorem limitingPopulationQuadVarIntegrand_zero_fun (x : EuclideanSpace ℝ (Fin d)) :
    limitingPopulationQuadVarIntegrand r γ ρ_r ρ_γ α 0 η x = 0 := by
  simp [limitingPopulationQuadVarIntegrand_apply]

/-- At deterministic scaling $\alpha = 0$, `ProbabilityTheory.limitingPopulationQuadVarIntegrand`
vanishes identically. -/
theorem limitingPopulationQuadVarIntegrand_zero_alpha (x : EuclideanSpace ℝ (Fin d)) :
    limitingPopulationQuadVarIntegrand r γ ρ_r ρ_γ 0 f η x = 0 := by
  simp [limitingPopulationQuadVarIntegrand_apply]

end DensityOperatorAPI

/-! ### 3. Standing Model Assumptions and Martingale / Nonlocal PDE Predicates -/

section ModelAssumptions

/-- Smooth nonnegative integrable interaction kernel
$\rho \in C^\infty(\mathbb{R}^d) \cap L^1(\mathbb{R}^d)$ with $\rho \ge 0$. -/
def IsNonnegIntegrableKernel {d : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ρ ∧ (∀ x, 0 ≤ ρ x) ∧ Integrable ρ volume

/-- Function-level definitional equality for `ProbabilityTheory.IsNonnegIntegrableKernel`. -/
theorem isNonnegIntegrableKernel_def {d : ℕ} :
    (IsNonnegIntegrableKernel : (EuclideanSpace ℝ (Fin d) → ℝ) → Prop) =
      fun ρ ↦ ContDiff ℝ (⊤ : ℕ∞) ρ ∧ (∀ x, 0 ≤ ρ x) ∧ Integrable ρ volume := by rfl

/-- Logical characterization of `ProbabilityTheory.IsNonnegIntegrableKernel`. -/
@[simp, grind =]
theorem isNonnegIntegrableKernel_iff {d : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsNonnegIntegrableKernel ρ ↔ ContDiff ℝ (⊤ : ℕ∞) ρ ∧ (∀ x, 0 ≤ ρ x) ∧ Integrable ρ volume := by
  rfl

/-- Positive witness: the unit-time Gaussian heat kernel `TauCeti.heatKernel 1` is an
`IsNonnegIntegrableKernel`. -/
theorem isNonnegIntegrableKernel_heatKernel_one (d : ℕ) :
    IsNonnegIntegrableKernel (TauCeti.heatKernel (1 : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ) :=
  ⟨TauCeti.contDiff_heatKernel 1, fun x ↦ (TauCeti.heatKernel_pos zero_lt_one x).le,
    TauCeti.integrable_heatKernel zero_lt_one⟩

/-- Negative witness: the constant $-1$ kernel is not an `IsNonnegIntegrableKernel`. -/
theorem not_isNonnegIntegrableKernel_neg_one (d : ℕ) :
    ¬ IsNonnegIntegrableKernel (fun _ : EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ)) :=
  fun h ↦ by linarith [h.2.1 0]

/-- Bounded $\alpha$-Hölder dispersal drift $b$ and diffusion matrix $C$ ($0 < \alpha \le 1$)
satisfying uniform strict ellipticity. -/
def IsHolderBoundedDispersal {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∃ α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧ (∃ Kb, HolderWith Kb α b) ∧ (∃ Mb, ∀ x, ‖b x‖ ≤ Mb) ∧
    (∀ i j, ∃ KC, HolderWith KC α (fun x ↦ C x i j)) ∧ (∃ MC, ∀ x i j, |C x i j| ≤ MC)) ∧
    IsUniformlyStrictlyElliptic C

/-- Function-level definitional equality for `ProbabilityTheory.IsHolderBoundedDispersal`. -/
theorem isHolderBoundedDispersal_def {d : ℕ} :
    (IsHolderBoundedDispersal :
      (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →
        (EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) → Prop) =
      fun b C ↦
        (∃ α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧ (∃ Kb, HolderWith Kb α b) ∧ (∃ Mb, ∀ x, ‖b x‖ ≤ Mb) ∧
          (∀ i j, ∃ KC, HolderWith KC α (fun x ↦ C x i j)) ∧
          (∃ MC, ∀ x i j, |C x i j| ≤ MC)) ∧
        IsUniformlyStrictlyElliptic C := by rfl

/-- Logical characterization of `ProbabilityTheory.IsHolderBoundedDispersal`. -/
@[simp, grind =]
theorem isHolderBoundedDispersal_iff {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    IsHolderBoundedDispersal b C ↔
      (∃ α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧ (∃ Kb, HolderWith Kb α b) ∧ (∃ Mb, ∀ x, ‖b x‖ ≤ Mb) ∧
        (∀ i j, ∃ KC, HolderWith KC α (fun x ↦ C x i j)) ∧
        (∃ MC, ∀ x i j, |C x i j| ≤ MC)) ∧
      IsUniformlyStrictlyElliptic C := by rfl

/-- Positive witness: zero drift $b \equiv 0$ and constant identity matrix $C \equiv I_d$ satisfy
`IsHolderBoundedDispersal`. -/
theorem isHolderBoundedDispersal_zero_one (d : ℕ) :
    IsHolderBoundedDispersal (fun _ : EuclideanSpace ℝ (Fin d) ↦ 0)
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  refine ⟨⟨1, zero_lt_one, le_rfl, ⟨0, fun _ _ ↦ by simp⟩, ⟨0, fun _ ↦ by simp⟩,
    fun i j ↦ ⟨0, fun _ _ ↦ by simp⟩, ⟨1, fun _ i j ↦ ?_⟩⟩,
    isUniformlyStrictlyElliptic_const_one d⟩
  simp only [Matrix.one_apply]; split_ifs <;> norm_num

/-- Negative witness: for $d \ge 1$, the zero diffusion matrix $C \equiv 0$ does not satisfy
`IsHolderBoundedDispersal`. -/
theorem not_isHolderBoundedDispersal_zero {d : ℕ} (hd : 0 < d)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ¬ IsHolderBoundedDispersal b
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : Matrix (Fin d) (Fin d) ℝ)) :=
  fun h ↦ not_isUniformlyStrictlyElliptic_zero hd h.2

/-- Local Lipschitz regularity on bounded nonnegative intervals $[0, m_0]$ together with uniform
upper boundedness and local boundedness on $m \ge 0$ for the fecundity/growth rate
$F(x, m)$. -/
def IsLocallyLipschitzBoundedAbove {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  (∀ m₀ : ℝ, 0 ≤ m₀ → ∃ L : ℝ, ∀ x (m₁ m₂ : ℝ),
    0 ≤ m₁ → m₁ ≤ m₀ → 0 ≤ m₂ → m₂ ≤ m₀ → |F x m₁ - F x m₂| ≤ L * |m₁ - m₂|) ∧
    (∃ M : ℝ, ∀ x (m : ℝ), 0 ≤ m → F x m ≤ M) ∧
    (∀ m : ℝ, 0 ≤ m → ∃ B : ℝ, ∀ x (k : ℝ), 0 ≤ k → k ≤ m → |F x k| ≤ B)

/-- Function-level definitional equality for
`ProbabilityTheory.IsLocallyLipschitzBoundedAbove`. -/
theorem isLocallyLipschitzBoundedAbove_def {d : ℕ} :
    (IsLocallyLipschitzBoundedAbove : (EuclideanSpace ℝ (Fin d) → ℝ → ℝ) → Prop) =
      fun F ↦ (∀ m₀ : ℝ, 0 ≤ m₀ → ∃ L : ℝ, ∀ x (m₁ m₂ : ℝ),
          0 ≤ m₁ → m₁ ≤ m₀ → 0 ≤ m₂ → m₂ ≤ m₀ → |F x m₁ - F x m₂| ≤ L * |m₁ - m₂|) ∧
        (∃ M : ℝ, ∀ x (m : ℝ), 0 ≤ m → F x m ≤ M) ∧
        (∀ m : ℝ, 0 ≤ m → ∃ B : ℝ, ∀ x (k : ℝ), 0 ≤ k → k ≤ m → |F x k| ≤ B) := by rfl

/-- Logical characterization of `ProbabilityTheory.IsLocallyLipschitzBoundedAbove`. -/
@[simp, grind =]
theorem isLocallyLipschitzBoundedAbove_iff {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    IsLocallyLipschitzBoundedAbove F ↔
      (∀ m₀ : ℝ, 0 ≤ m₀ → ∃ L : ℝ, ∀ x (m₁ m₂ : ℝ),
        0 ≤ m₁ → m₁ ≤ m₀ → 0 ≤ m₂ → m₂ ≤ m₀ → |F x m₁ - F x m₂| ≤ L * |m₁ - m₂|) ∧
      (∃ M : ℝ, ∀ x (m : ℝ), 0 ≤ m → F x m ≤ M) ∧
      (∀ m : ℝ, 0 ≤ m → ∃ B : ℝ, ∀ x (k : ℝ), 0 ≤ k → k ≤ m → |F x k| ≤ B) := by rfl

/-- Positive witness: the Fisher--KPP logistic growth rate $F(x, m) = 1 - m$ satisfies
`IsLocallyLipschitzBoundedAbove` on $m \ge 0$. -/
theorem isLocallyLipschitzBoundedAbove_one_sub (d : ℕ) :
    IsLocallyLipschitzBoundedAbove (fun (_ : EuclideanSpace ℝ (Fin d)) (m : ℝ) ↦ 1 - m) := by
  refine ⟨fun _ _ ↦ ⟨1, fun _ m₁ m₂ _ _ _ _ ↦ ?_⟩, ⟨1, fun _ m hm ↦ by linarith⟩,
    fun m _ ↦ ⟨max 1 (m - 1), fun _ k hk0 hkm ↦ abs_le.mpr ?_⟩⟩
  · rw [one_mul, show (1 - m₁) - (1 - m₂) = -(m₁ - m₂) by ring, abs_neg]
  · exact ⟨by linarith [le_max_right (1 : ℝ) (m - 1)], by linarith [le_max_left (1 : ℝ) (m - 1)]⟩

/-- Positive witness: the truncated logistic rate $F(x, m) = 1 - \max(m, 0)$ satisfies
`IsLocallyLipschitzBoundedAbove`. -/
theorem isLocallyLipschitzBoundedAbove_one_sub_posPart (d : ℕ) :
    IsLocallyLipschitzBoundedAbove
      (fun (_ : EuclideanSpace ℝ (Fin d)) (m : ℝ) ↦ 1 - max m 0) := by
  refine ⟨fun _ _ ↦ ⟨1, fun _ m₁ m₂ _ _ _ _ ↦ ?_⟩,
    ⟨1, fun _ m _ ↦ by linarith [le_max_right m 0]⟩,
    fun m _ ↦ ⟨max 1 (max m 0 - 1), fun _ k _ hk ↦ abs_le.mpr ?_⟩⟩
  · rw [one_mul, show (1 - max m₁ 0) - (1 - max m₂ 0) = max m₂ 0 - max m₁ 0 by ring, abs_sub_comm]
    exact abs_max_sub_max_le_abs m₁ m₂ 0
  · have hmax : max k 0 ≤ max m 0 := max_le_max_right 0 hk
    exact ⟨by linarith [le_max_right (1 : ℝ) (max m 0 - 1)],
      by linarith [le_max_right k 0, le_max_left (1 : ℝ) (max m 0 - 1)]⟩

/-- Positive witness: the identically zero rate $F \equiv 0$ satisfies
`IsLocallyLipschitzBoundedAbove`. -/
theorem isLocallyLipschitzBoundedAbove_zero (d : ℕ) :
    IsLocallyLipschitzBoundedAbove (fun (_ : EuclideanSpace ℝ (Fin d)) (_ : ℝ) ↦ (0 : ℝ)) :=
  ⟨fun _ _ ↦ ⟨0, fun _ _ _ _ _ _ _ ↦ by simp⟩, ⟨0, fun _ _ _ ↦ le_rfl⟩,
    fun _ _ ↦ ⟨0, fun _ _ _ _ ↦ by simp⟩⟩

/-- Negative witness: $(x, m) \mapsto m$ is unbounded above on $m \ge 0$ and hence does not
satisfy `IsLocallyLipschitzBoundedAbove`. -/
theorem not_isLocallyLipschitzBoundedAbove_snd (d : ℕ) :
    ¬ IsLocallyLipschitzBoundedAbove (fun (_ : EuclideanSpace ℝ (Fin d)) (m : ℝ) ↦ m) := by
  rintro ⟨_, ⟨M, hM⟩, _⟩
  linarith [hM 0 (max M 0 + 1) (by positivity), le_max_left M 0]

/-- Bounded $C^2$ reproduction probability $r(x, m) \in [0, 1]$ and bounded nonnegative branching
rate $\gamma(x, m) \ge 0$ for $m \ge 0$ with bounded first and second Fréchet derivatives on
$\mathbb{R}^d \times \mathbb{R}_{\ge 0}$. -/
def IsBoundedC2Reproduction {d : ℕ} (r γ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  (∀ x m, 0 ≤ m → 0 ≤ r x m ∧ r x m ≤ 1) ∧
    (∀ x m, 0 ≤ m → 0 ≤ γ x m) ∧
    (∃ M : ℝ, ∀ x m, 0 ≤ m → γ x m ≤ M) ∧
    HasBoundedFirstSecondDerivsOnNonneg (Function.uncurry r) ∧
    HasBoundedFirstSecondDerivsOnNonneg (Function.uncurry γ)

/-- Function-level definitional equality for `ProbabilityTheory.IsBoundedC2Reproduction`. -/
theorem isBoundedC2Reproduction_def {d : ℕ} :
    (IsBoundedC2Reproduction :
      (EuclideanSpace ℝ (Fin d) → ℝ → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ → ℝ) → Prop) =
      fun r γ ↦
        (∀ x m, 0 ≤ m → 0 ≤ r x m ∧ r x m ≤ 1) ∧
        (∀ x m, 0 ≤ m → 0 ≤ γ x m) ∧
        (∃ M : ℝ, ∀ x m, 0 ≤ m → γ x m ≤ M) ∧
        HasBoundedFirstSecondDerivsOnNonneg (Function.uncurry r) ∧
        HasBoundedFirstSecondDerivsOnNonneg (Function.uncurry γ) := by rfl

/-- Logical characterization of `ProbabilityTheory.IsBoundedC2Reproduction`. -/
@[simp, grind =]
theorem isBoundedC2Reproduction_iff {d : ℕ} (r γ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    IsBoundedC2Reproduction r γ ↔
      (∀ x m, 0 ≤ m → 0 ≤ r x m ∧ r x m ≤ 1) ∧
      (∀ x m, 0 ≤ m → 0 ≤ γ x m) ∧
      (∃ M : ℝ, ∀ x m, 0 ≤ m → γ x m ≤ M) ∧
      HasBoundedFirstSecondDerivsOnNonneg (Function.uncurry r) ∧
      HasBoundedFirstSecondDerivsOnNonneg (Function.uncurry γ) := by rfl

/-- Positive witness: constant unit reproduction probability $r \equiv 1$ and branching rate
$\gamma \equiv 1$ satisfy `IsBoundedC2Reproduction`. -/
theorem isBoundedC2Reproduction_const_one (d : ℕ) :
    IsBoundedC2Reproduction (fun (_ : EuclideanSpace ℝ (Fin d)) (_ : ℝ) ↦ (1 : ℝ))
      (fun _ _ ↦ (1 : ℝ)) :=
  ⟨fun _ _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ _ _ ↦ zero_le_one, ⟨1, fun _ _ _ ↦ le_rfl⟩,
    hasBoundedFirstSecondDerivsOnNonneg_const 1, hasBoundedFirstSecondDerivsOnNonneg_const 1⟩

private theorem hasBoundedFirstSecondDerivsOnNonneg_inv_one_add (d : ℕ) :
    HasBoundedFirstSecondDerivsOnNonneg
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (1 + p.2)⁻¹) := by
  let s : Set (EuclideanSpace ℝ (Fin d) × ℝ) := Set.univ ×ˢ Set.Ici (0 : ℝ)
  let φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ (1 + p.2)⁻¹
  let L : EuclideanSpace ℝ (Fin d) × ℝ →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simp [L, Prod.norm_def]
  have hca : ∀ p ∈ s, ContDiffAt ℝ 2 φ p := fun p hp ↦
    (contDiffAt_const.add contDiffAt_snd).inv (by linarith [Set.mem_Ici.mp hp.2])
  have hderiv : ∀ q : EuclideanSpace ℝ (Fin d) × ℝ, 1 + q.2 ≠ 0 →
      HasFDerivAt φ ((-1 / (1 + q.2) ^ 2) • L) q := fun q hq ↦
    ((hasDerivAt_id q.2).const_add 1).inv hq |>.comp_hasFDerivAt q L.hasFDerivAt
  refine ⟨fun p hp ↦ (hca p hp).contDiffWithinAt, ⟨1, fun p hp ↦ ?_⟩, ⟨2, fun p hp ↦ ?_⟩⟩
  · have hp0 : 0 ≤ p.2 := Set.mem_Ici.mp hp.2
    have hp_pos : 0 < 1 + p.2 := by linarith
    rw [fderivWithin_eq_fderiv (hs.uniqueDiffWithinAt hp)
      ((hca p hp).differentiableAt two_ne_zero), (hderiv p hp_pos.ne').fderiv]
    have h1 : ‖-1 / (1 + p.2) ^ 2‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_of_pos (sq_pos_of_pos hp_pos)]
      exact div_le_one_of_le₀ (by nlinarith) (by positivity)
    simpa using (norm_smul_le (-1 / (1 + p.2) ^ 2) L).trans
      (mul_le_mul h1 hL (norm_nonneg L) zero_le_one)
  · have hp0 : 0 ≤ p.2 := Set.mem_Ici.mp hp.2
    have hp_pos : 0 < 1 + p.2 := by linarith
    have hev : fderiv ℝ φ =ᶠ[𝓝 p] fun q ↦ (-1 / (1 + q.2) ^ 2) • L := by
      filter_upwards [(isOpen_ne.preimage (continuous_const.add continuous_snd)).mem_nhds
        hp_pos.ne'] with q hq
      exact (hderiv q hq).fderiv
    have hsq : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2) (2 * (1 + p.2)) p.2 := by
      simpa using ((hasDerivAt_id p.2).const_add 1).fun_pow 2
    have hinv2 : HasDerivAt (fun t : ℝ ↦ -1 / (1 + t) ^ 2) (2 / (1 + p.2) ^ 3) p.2 := by
      simpa [neg_div, one_div] using ((hsq.inv (pow_ne_zero 2 hp_pos.ne')).fun_neg).congr_deriv
        (by field_simp : -(-(2 * (1 + p.2)) / ((1 + p.2) ^ 2) ^ 2) = 2 / (1 + p.2) ^ 3)
    have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ (-1 / (1 + q.2) ^ 2) • L)
        (((2 / (1 + p.2) ^ 3) • L).smulRight L) p :=
      (hinv2.comp_hasFDerivAt p L.hasFDerivAt).smul_const L
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (hca p hp) hp]
    refine ContinuousMultilinearMap.opNorm_le_bound (by norm_num) fun m ↦ ?_
    rw [Fin.prod_univ_two, iteratedFDeriv_two_apply, hev.fderiv_eq, h2.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
      smul_eq_mul, Real.norm_eq_abs, abs_mul]
    have hm : ∀ k : Fin 2, |(m k).2| ≤ ‖m k‖ := fun k ↦ by
      simp [Real.norm_eq_abs, Prod.norm_def]
    have hpow : (1 : ℝ) ≤ (1 + p.2) ^ 3 := one_le_pow₀ (by linarith)
    have hcoeff : |2 / (1 + p.2) ^ 3| ≤ 2 := (abs_of_pos (by positivity)).trans_le <|
      div_le_of_le_mul₀ (by positivity) (by positivity) (by linarith)
    exact (mul_le_mul (mul_le_mul hcoeff (hm 0) (abs_nonneg _) (by positivity))
      (hm 1) (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Positive witness: the saturating reproduction probability $r(x, m) = (1 + m)^{-1}$ on
$m \ge 0$ with constant branching rate $\gamma \equiv 1$ satisfies `IsBoundedC2Reproduction`. -/
theorem isBoundedC2Reproduction_inv_one_add (d : ℕ) :
    IsBoundedC2Reproduction (fun (_ : EuclideanSpace ℝ (Fin d)) (m : ℝ) ↦ (1 + m)⁻¹)
      (fun _ _ ↦ (1 : ℝ)) :=
  ⟨fun _ m hm ↦ ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩,
    fun _ _ _ ↦ zero_le_one, ⟨1, fun _ _ _ ↦ le_rfl⟩,
    hasBoundedFirstSecondDerivsOnNonneg_inv_one_add d,
    hasBoundedFirstSecondDerivsOnNonneg_const 1⟩

/-- Negative witness: constant $r \equiv 2$ exceeds $1$ and violates `IsBoundedC2Reproduction`. -/
theorem not_isBoundedC2Reproduction_two (d : ℕ) :
    ¬ IsBoundedC2Reproduction (fun (_ : EuclideanSpace ℝ (Fin d)) (_ : ℝ) ↦ (2 : ℝ))
      (fun _ _ ↦ (1 : ℝ)) := fun h ↦ by linarith [(h.1 0 0 le_rfl).2]

/-- Linear growth bound
$|\gamma(x, \rho_\gamma * \eta(x)) J_\theta(f \, r(\cdot, \rho_r * \eta))(x)|
\le C_f (1 + |f(x)|)$ for $C^2$ observables with directional bounds $(M_1, M_2)$. -/
def SatisfiesWeightedJumpBound {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (r γ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ρ_r ρ_γ : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℝ) : Prop :=
  ∀ M₁ M₂ : ℝ, 0 ≤ M₁ → 0 ≤ M₂ → ∃ Cf : ℝ, 0 ≤ Cf ∧
    ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
      (η : Measure (EuclideanSpace ℝ (Fin d))),
      ContDiff ℝ 2 f → HasDirectionalDerivBounds f M₁ M₂ → IsFiniteMeasure η →
      |kernelDensityEval ρ_γ γ η x * dispersalWeightedJumpOp b C r ρ_r θ f η x| ≤ Cf * (1 + |f x|)

/-- Function-level definitional equality for `ProbabilityTheory.SatisfiesWeightedJumpBound`. -/
theorem satisfiesWeightedJumpBound_def {d : ℕ} :
    (SatisfiesWeightedJumpBound :
      (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →
        (EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) →
        (EuclideanSpace ℝ (Fin d) → ℝ → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ → ℝ) →
        (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ → Prop) =
      fun b C r γ ρ_r ρ_γ θ ↦
        ∀ M₁ M₂ : ℝ, 0 ≤ M₁ → 0 ≤ M₂ → ∃ Cf : ℝ, 0 ≤ Cf ∧
          ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
            (η : Measure (EuclideanSpace ℝ (Fin d))),
            ContDiff ℝ 2 f → HasDirectionalDerivBounds f M₁ M₂ → IsFiniteMeasure η →
            |kernelDensityEval ρ_γ γ η x * dispersalWeightedJumpOp b C r ρ_r θ f η x| ≤
              Cf * (1 + |f x|) := by rfl

/-- Logical characterization of `ProbabilityTheory.SatisfiesWeightedJumpBound`. -/
@[simp, grind =]
theorem satisfiesWeightedJumpBound_iff {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (r γ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ρ_r ρ_γ : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℝ) :
    SatisfiesWeightedJumpBound b C r γ ρ_r ρ_γ θ ↔
      ∀ M₁ M₂ : ℝ, 0 ≤ M₁ → 0 ≤ M₂ → ∃ Cf : ℝ, 0 ≤ Cf ∧
        ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
          (η : Measure (EuclideanSpace ℝ (Fin d))),
          ContDiff ℝ 2 f → HasDirectionalDerivBounds f M₁ M₂ → IsFiniteMeasure η →
          |kernelDensityEval ρ_γ γ η x * dispersalWeightedJumpOp b C r ρ_r θ f η x| ≤
            Cf * (1 + |f x|) := by rfl

/-- Nonnegativity of the effective death rate
$r(x, \rho_r * \eta(x)) \gamma(x, \rho_\gamma * \eta(x)) - \theta^{-1} F(x, \rho_F * \eta(x))$
for every finite measure $\eta$ and $x \in \mathbb{R}^d$. -/
def HasNonnegEffectiveDeath {d : ℕ} (r γ F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (ρ_r ρ_γ ρ_F : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ) : Prop :=
  ∀ (η : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)),
    IsFiniteMeasure η → 0 ≤ effectiveDeathRate r γ F ρ_r ρ_γ ρ_F θ η x

/-- Function-level definitional equality for `ProbabilityTheory.HasNonnegEffectiveDeath`. -/
theorem hasNonnegEffectiveDeath_def {d : ℕ} :
    (HasNonnegEffectiveDeath :
      (EuclideanSpace ℝ (Fin d) → ℝ → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ → ℝ) →
        (EuclideanSpace ℝ (Fin d) → ℝ → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
        (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ → Prop) =
      fun r γ F ρ_r ρ_γ ρ_F θ ↦
        ∀ (η : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)),
          IsFiniteMeasure η → 0 ≤ effectiveDeathRate r γ F ρ_r ρ_γ ρ_F θ η x := by rfl

/-- Logical characterization of `ProbabilityTheory.HasNonnegEffectiveDeath`. -/
@[simp, grind =]
theorem hasNonnegEffectiveDeath_iff {d : ℕ} (r γ F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (ρ_r ρ_γ ρ_F : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ) :
    HasNonnegEffectiveDeath r γ F ρ_r ρ_γ ρ_F θ ↔
      ∀ (η : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)),
        IsFiniteMeasure η → 0 ≤ effectiveDeathRate r γ F ρ_r ρ_γ ρ_F θ η x := by rfl

/-- Positive witness: zero drift $b \equiv 0$, identity covariance $C \equiv I_d$, unit rates
$r \equiv 1$, $\gamma \equiv 1$, and $\theta = 1$ satisfy `SatisfiesWeightedJumpBound`. -/
theorem satisfiesWeightedJumpBound_zero_one (d : ℕ)
    (ρ_r ρ_γ : EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesWeightedJumpBound (fun _ ↦ 0) (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) ρ_r ρ_γ 1 := by
  intro M₁ M₂ hM₁ _
  let μ₀ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  let Cf : ℝ := ((d : ℝ) * M₁) * ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ∂μ₀
  have hCf_nn : 0 ≤ Cf :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hM₁) (integral_nonneg fun z ↦ norm_nonneg z)
  refine ⟨Cf, hCf_nn, fun f x η hf hbnd _ ↦ ?_⟩
  have hkern : gaussianDispersalKernel
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : EuclideanSpace ℝ (Fin d)))
      (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 1 x = μ₀.map (fun z ↦ x + z) := by
    rw [gaussianDispersalKernel_apply, multivariateGaussian]
    simp only [inv_one, one_smul, add_zero, CFC.sqrt_one]
    congr 1; ext z i; simp
  have hgrad : ∀ y : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ f y‖ ≤ (d : ℝ) * M₁ := fun y ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg d) hM₁) fun v ↦ ?_
    have hpart : ∀ i : Fin d, |euclidPartial i f y| ≤ M₁ := fun i ↦ by
      have hpos : euclidPartial i f y ≤ M₁ := by
        simpa [euclidPartial_apply, Pi.single_apply] using
          hbnd.1 y (EuclideanSpace.single i 1) (by simp [PiLp.norm_single])
      have hneg : -euclidPartial i f y ≤ M₁ := by
        simpa [euclidPartial_apply, Pi.single_apply] using
          hbnd.1 y (-EuclideanSpace.single i 1) (by simp [norm_neg, PiLp.norm_single])
      exact abs_le.mpr ⟨by linarith, hpos⟩
    have hfv : fderiv ℝ f y v = ∑ i : Fin d, v i * euclidPartial i f y := by
      conv_lhs =>
        rw [show v = ∑ i : Fin d, v i • EuclideanSpace.single i 1 by
          simpa [EuclideanSpace.basisFun_apply] using
            ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm]
      simp [euclidPartial_apply]
    rw [hfv, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun _ ↦ ‖v‖ * M₁) fun i _ ↦ ?_).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
    rw [abs_mul]
    exact mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i)
      (hpart i) (abs_nonneg _) (norm_nonneg v)
  have hmvt : ∀ z : EuclideanSpace ℝ (Fin d), |f (x + z) - f x| ≤ ((d : ℝ) * M₁) * ‖z‖ := fun z ↦
    by simpa [Real.norm_eq_abs, add_sub_cancel_left] using
      Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _ ↦ hf.differentiable two_ne_zero y)
        (fun y _ ↦ hgrad y) convex_univ (Set.mem_univ x) (Set.mem_univ (x + z))
  have hint_norm : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖) μ₀ :=
    (IsGaussian.integrable_id (μ := μ₀)).norm
  have hint_diff : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ f (x + z) - f x) μ₀ :=
    Integrable.mono' (hint_norm.const_mul ((d : ℝ) * M₁))
      ((hf.continuous.comp (continuous_const_add x)).sub continuous_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hmvt z)
  have hmap_int : ∫ y, (f y - f x) ∂(μ₀.map (fun z ↦ x + z)) = ∫ z, (f (x + z) - f x) ∂μ₀ :=
    integral_map (by fun_prop) (hf.continuous.sub continuous_const).aestronglyMeasurable
  have hr : (fun z ↦ f z * kernelDensityEval ρ_r (fun _ _ ↦ 1) η z) = f := by ext z; simp
  rw [show kernelDensityEval ρ_γ (fun _ _ ↦ 1) η x = 1 from rfl, one_mul,
    dispersalWeightedJumpOp_apply, hr, gaussianJumpOp_apply, one_mul, hkern, hmap_int]
  have habs : |∫ z, (f (x + z) - f x) ∂μ₀| ≤ Cf := abs_integral_le_integral_abs.trans <|
    (integral_mono hint_diff.abs (hint_norm.const_mul _) hmvt).trans (by rw [integral_const_mul])
  exact habs.trans (le_mul_of_one_le_right hCf_nn (by linarith [abs_nonneg (f x)]))

/-- Negative witness: unbounded quadratic drift $b(x) = \|x\|^2 e_0$ with zero diffusion
$C \equiv 0$ violates `SatisfiesWeightedJumpBound` on $\mathbb{R}^1$. -/
theorem not_satisfiesWeightedJumpBound_unbounded_drift :
    ¬ SatisfiesWeightedJumpBound
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ (‖x‖ ^ 2) • EuclideanSpace.single 0 1)
      (fun _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 1 := by
  intro h
  rcases h 1 0 zero_le_one le_rfl with ⟨Cf, hCf, hbound⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hbnd : HasDirectionalDerivBounds L 1 0 := by
    have hp0 : ∀ y : EuclideanSpace ℝ (Fin 1), euclidPartial 0 L y = 1 := fun y ↦ by
      rw [euclidPartial_apply, L.fderiv]; simp [L]
    refine ⟨fun y z hz ↦ ?_, fun y z _ ↦ by
      rw [Fin.sum_univ_one, Fin.sum_univ_one, funext hp0]; simp⟩
    have hz0 : z 0 ≤ 1 := (le_abs_self (z 0)).trans
      (by simpa [hz, Real.norm_eq_abs] using PiLp.norm_apply_le z 0)
    rw [Fin.sum_univ_one, hp0 y, mul_one]; exact hz0
  let x : EuclideanSpace ℝ (Fin 1) := (Cf + 2) • e₀
  have hx_norm : ‖x‖ = Cf + 2 := by
    simp [x, norm_smul, he₀, abs_of_pos (by positivity : 0 < Cf + 2)]
  have hdirac : ∀ μ : EuclideanSpace ℝ (Fin 1),
      multivariateGaussian μ (0 : Matrix (Fin 1) (Fin 1) ℝ) = Measure.dirac μ := fun μ ↦ by
    rw [multivariateGaussian]; simp [Measure.map_const]
  have heval := hbound L x 0 L.contDiff hbnd inferInstance
  have hr : (fun z ↦ L z * kernelDensityEval (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ 1) 0 z) = L := by
    ext z; simp
  rw [show kernelDensityEval (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ 1) 0 x = 1 from rfl, one_mul,
    dispersalWeightedJumpOp_apply, hr, gaussianJumpOp_apply, one_mul,
    gaussianDispersalKernel_apply] at heval
  simp only [inv_one, one_smul, smul_zero, hdirac, integral_dirac] at heval
  have hjump : L (x + (‖x‖ ^ 2) • e₀) - L x = (Cf + 2) ^ 2 := by
    change x 0 + ‖x‖ ^ 2 * e₀ 0 - x 0 = (Cf + 2) ^ 2
    rw [hx_norm, show e₀ 0 = 1 by simp [e₀]]; ring
  have hfx : |L x| = Cf + 2 := by
    simp [L, show x 0 = Cf + 2 by simp [x, e₀], abs_of_pos (by positivity : 0 < Cf + 2)]
  rw [hjump, abs_of_pos (by positivity), hfx] at heval
  nlinarith

/-- Positive witness: $r \equiv 1$, $\gamma \equiv 1$, $F \equiv 0$, and $\theta = 1$ satisfy
`HasNonnegEffectiveDeath`. -/
theorem hasNonnegEffectiveDeath_const_one_zero (d : ℕ)
    (ρ_r ρ_γ ρ_F : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasNonnegEffectiveDeath (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 0) ρ_r ρ_γ ρ_F 1 := by
  intro η x _; simp [effectiveDeathRate_apply]

/-- Negative witness: $r \equiv 0$, $\gamma \equiv 0$, $F \equiv 1$, and $\theta = 1$ fail
`HasNonnegEffectiveDeath`. -/
theorem not_hasNonnegEffectiveDeath_zero_one (d : ℕ)
    (ρ_r ρ_γ ρ_F : EuclideanSpace ℝ (Fin d) → ℝ) :
    ¬ HasNonnegEffectiveDeath (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 1) ρ_r ρ_γ ρ_F 1 :=
  fun h ↦ by have h0 := h 0 0 inferInstance; simp at h0; linarith

end ModelAssumptions

/-! ### 4. Martingale and Nonlocal PDE Solution Predicates -/

/-- Microscopic $(N, \theta)$ martingale problem predicate for a càdlàg finite-measure population
process $\eta_t$ starting from an $N$-scaled atomic measure $\eta_0$. -/
def IsPopulationMartingaleSolution {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (η₀ : Ω → FiniteMeasure (EuclideanSpace ℝ (Fin d)))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (r γ F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ρ_r ρ_γ ρ_F : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ N : ℝ) (η : ℝ≥0 → Ω → FiniteMeasure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure P ∧ 0 < θ ∧
    (∀ᵐ ω ∂P, MeasureTheory.IsScaledAtomicMeasure N (η₀ ω).toMeasure) ∧
    (∀ᵐ ω ∂P, η 0 ω = η₀ ω) ∧ (∀ ω, IsCadlag (fun t ↦ η t ω)) ∧
    ∀ f, IsBoundedSmooth f →
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P, IntervalIntegrable
        (fun s : ℝ ↦ measurePairing
          (populationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F θ f (η s.toNNReal ω).toMeasure)
          (η s.toNNReal ω).toMeasure) volume 0 (t : ℝ)) ∧
      Martingale (dynkinProcess (fun _ ν ↦ measurePairing
        (populationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F θ f ν.toMeasure) ν.toMeasure)
        η (fun ν ↦ measurePairing f ν.toMeasure)) ℱ P ∧
      IsPredictableQuadVar ℱ P (dynkinProcess (fun _ ν ↦ measurePairing
        (populationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F θ f ν.toMeasure) ν.toMeasure)
        η (fun ν ↦ measurePairing f ν.toMeasure))
        (fun t ω ↦ ∫ s in Ioc (0 : ℝ≥0) t, measurePairing
          (populationPreQuadVarIntegrand b C r γ F ρ_r ρ_γ ρ_F θ N f (η s ω).toMeasure)
          (η s ω).toMeasure ∂nnvolume)

/-- Macroscopic limiting martingale problem predicate at scaling $\theta / N \to \alpha \ge 0$
for a càdlàg finite-measure process $\eta_t$. -/
def IsLimitingPopulationMartingaleSolution {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (η₀ : Ω → FiniteMeasure (EuclideanSpace ℝ (Fin d)))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (r γ F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ρ_r ρ_γ ρ_F : EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ) (η : ℝ≥0 → Ω → FiniteMeasure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure P ∧ 0 ≤ α ∧ (∀ᵐ ω ∂P, η 0 ω = η₀ ω) ∧
    (∀ ω, IsCadlag (fun t ↦ η t ω)) ∧
    ∀ f, IsBoundedSmooth f →
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P, IntervalIntegrable
        (fun s : ℝ ↦ measurePairing
          (limitingPopulationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F f (η s.toNNReal ω).toMeasure)
          (η s.toNNReal ω).toMeasure) volume 0 (t : ℝ)) ∧
      Martingale (dynkinProcess (fun _ ν ↦ measurePairing
        (limitingPopulationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F f ν.toMeasure) ν.toMeasure)
        η (fun ν ↦ measurePairing f ν.toMeasure)) ℱ P ∧
      IsPredictableQuadVar ℱ P (dynkinProcess (fun _ ν ↦ measurePairing
        (limitingPopulationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F f ν.toMeasure) ν.toMeasure)
        η (fun ν ↦ measurePairing f ν.toMeasure))
        (fun t ω ↦ ∫ s in Ioc (0 : ℝ≥0) t, measurePairing
          (limitingPopulationQuadVarIntegrand r γ ρ_r ρ_γ α f (η s ω).toMeasure)
          (η s ω).toMeasure ∂nnvolume)

/-- Deterministic weak nonlocal PDE solution predicate: for every $f \in C^\infty_b(\mathbb{R}^d)$,
$t \mapsto \langle f, \eta_t \rangle$ is right-continuous at $0$ and satisfies
$\frac{\mathrm{d}}{\mathrm{d}t}\langle f, \eta_t \rangle =
\langle \mathcal{L} f(\eta_t), \eta_t \rangle$ for all $t > 0$. -/
def IsWeakNonlocalPDESolution {d : ℕ}
    (η₀ : FiniteMeasure (EuclideanSpace ℝ (Fin d)))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (r γ F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ρ_r ρ_γ ρ_F : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin d))) : Prop :=
  η 0 = η₀ ∧
    ∀ f, IsBoundedSmooth f →
      ContinuousWithinAt (fun t : ℝ ↦ measurePairing f (η t).toMeasure) (Ici 0) 0 ∧
      ∀ t : ℝ, 0 < t →
        HasDerivAt (fun s : ℝ ↦ measurePairing f (η s).toMeasure)
          (measurePairing
            (limitingPopulationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F f (η t).toMeasure)
            (η t).toMeasure)
          t

section SolutionAPI

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
  (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
  (r γ F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ρ_r ρ_γ ρ_F : EuclideanSpace ℝ (Fin d) → ℝ)
  (θ N α : ℝ)

private theorem isPredictableQuadVar_zero :
    IsPredictableQuadVar ℱ P 0 0 := by
  rw [isPredictableQuadVar_iff]
  refine ⟨fun _ ↦ stronglyMeasurable_zero, fun _ ↦ integrable_zero _ _ P, EventuallyEq.rfl,
    Filter.Eventually.of_forall fun _ ↦ ⟨continuous_const, monotone_const⟩, ?_⟩
  convert martingale_zero ℝ ℱ P using 1; ext; simp

/-- Function-level definitional equality for
`ProbabilityTheory.IsPopulationMartingaleSolution`. -/
theorem isPopulationMartingaleSolution_def
    (η₀ : Ω → FiniteMeasure (EuclideanSpace ℝ (Fin d))) :
    IsPopulationMartingaleSolution ℱ P η₀ b C r γ F ρ_r ρ_γ ρ_F θ N =
      fun η ↦ IsProbabilityMeasure P ∧ 0 < θ ∧
        (∀ᵐ ω ∂P, MeasureTheory.IsScaledAtomicMeasure N (η₀ ω).toMeasure) ∧
        (∀ᵐ ω ∂P, η 0 ω = η₀ ω) ∧ (∀ ω, IsCadlag (fun t ↦ η t ω)) ∧
        ∀ f, IsBoundedSmooth f →
          (∀ t : ℝ≥0, ∀ᵐ ω ∂P, IntervalIntegrable (fun s : ℝ ↦ measurePairing
            (populationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F θ f (η s.toNNReal ω).toMeasure)
            (η s.toNNReal ω).toMeasure) volume 0 (t : ℝ)) ∧
          Martingale (dynkinProcess (fun _ ν ↦ measurePairing
            (populationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F θ f ν.toMeasure) ν.toMeasure)
            η (fun ν ↦ measurePairing f ν.toMeasure)) ℱ P ∧
          IsPredictableQuadVar ℱ P (dynkinProcess (fun _ ν ↦ measurePairing
            (populationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F θ f ν.toMeasure) ν.toMeasure)
            η (fun ν ↦ measurePairing f ν.toMeasure)) (fun t ω ↦ ∫ s in Ioc (0 : ℝ≥0) t,
            measurePairing (populationPreQuadVarIntegrand b C r γ F ρ_r ρ_γ ρ_F θ N f
              (η s ω).toMeasure) (η s ω).toMeasure ∂nnvolume) := by rfl

/-- Logical characterization of `ProbabilityTheory.IsPopulationMartingaleSolution`. -/
@[simp, grind =]
theorem isPopulationMartingaleSolution_iff
    (η₀ : Ω → FiniteMeasure (EuclideanSpace ℝ (Fin d)))
    (η : ℝ≥0 → Ω → FiniteMeasure (EuclideanSpace ℝ (Fin d))) :
    IsPopulationMartingaleSolution ℱ P η₀ b C r γ F ρ_r ρ_γ ρ_F θ N η ↔
      IsProbabilityMeasure P ∧ 0 < θ ∧
        (∀ᵐ ω ∂P, MeasureTheory.IsScaledAtomicMeasure N (η₀ ω).toMeasure) ∧
        (∀ᵐ ω ∂P, η 0 ω = η₀ ω) ∧ (∀ ω, IsCadlag (fun t ↦ η t ω)) ∧
        ∀ f, IsBoundedSmooth f →
          (∀ t : ℝ≥0, ∀ᵐ ω ∂P, IntervalIntegrable (fun s : ℝ ↦ measurePairing
            (populationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F θ f (η s.toNNReal ω).toMeasure)
            (η s.toNNReal ω).toMeasure) volume 0 (t : ℝ)) ∧
          Martingale (dynkinProcess (fun _ ν ↦ measurePairing
            (populationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F θ f ν.toMeasure) ν.toMeasure)
            η (fun ν ↦ measurePairing f ν.toMeasure)) ℱ P ∧
          IsPredictableQuadVar ℱ P (dynkinProcess (fun _ ν ↦ measurePairing
            (populationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F θ f ν.toMeasure) ν.toMeasure)
            η (fun ν ↦ measurePairing f ν.toMeasure)) (fun t ω ↦ ∫ s in Ioc (0 : ℝ≥0) t,
            measurePairing (populationPreQuadVarIntegrand b C r γ F ρ_r ρ_γ ρ_F θ N f
              (η s ω).toMeasure) (η s ω).toMeasure ∂nnvolume) := by rfl

/-- Almost-sure Lebesgue integrability on `[0, t]` of the drift pairing from
`ProbabilityTheory.IsPopulationMartingaleSolution`. -/
theorem IsPopulationMartingaleSolution.integrableOn_Icc
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {η₀ : Ω → FiniteMeasure (EuclideanSpace ℝ (Fin d))}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {r γ F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ρ_r ρ_γ ρ_F : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ N : ℝ} {η : ℝ≥0 → Ω → FiniteMeasure (EuclideanSpace ℝ (Fin d))}
    (hη : IsPopulationMartingaleSolution ℱ P η₀ b C r γ F ρ_r ρ_γ ρ_F θ N η)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedSmooth f) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ measurePairing
      (populationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F θ f (η s.toNNReal ω).toMeasure)
      (η s.toNNReal ω).toMeasure) (Icc 0 (t : ℝ)) volume :=
  ((hη.2.2.2.2.2 f hf).1 t).mono fun _ hω ↦
    (intervalIntegrable_zero_coe_iff_integrableOn_Icc _ t).mp hω

/-- Positive witness: the identically zero finite-measure process solves the microscopic
$(N, \theta)$ population martingale problem from initial measure $\eta_0 = 0$. -/
theorem isPopulationMartingaleSolution_zero [IsProbabilityMeasure P] :
    IsPopulationMartingaleSolution ℱ P 0 b C r γ F ρ_r ρ_γ ρ_F 1 1
      (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : FiniteMeasure (EuclideanSpace ℝ (Fin d)))) := by
  refine ⟨inferInstance, zero_lt_one,
    Filter.Eventually.of_forall fun _ ↦ MeasureTheory.isScaledAtomicMeasure_zero zero_lt_one,
    Filter.Eventually.of_forall fun _ ↦ rfl, fun _ ↦ continuous_const.isCadlag, fun f _ ↦ ?_⟩
  have hdyn : dynkinProcess (fun _ ν ↦ measurePairing
      (populationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F 1 f ν.toMeasure) ν.toMeasure)
      (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : FiniteMeasure (EuclideanSpace ℝ (Fin d))))
      (fun ν ↦ measurePairing f ν.toMeasure) = 0 := by
    ext t ω; simp [dynkinProcess_apply, FiniteMeasure.toMeasure_zero, measurePairing_zero_measure]
  have hqv : (fun (t : ℝ≥0) (_ : Ω) ↦ ∫ s in Ioc (0 : ℝ≥0) t, measurePairing
      (populationPreQuadVarIntegrand b C r γ F ρ_r ρ_γ ρ_F 1 1 f 0) 0 ∂nnvolume) = 0 := by
    ext t ω; simp [measurePairing_zero_measure]
  refine ⟨fun t ↦ Filter.Eventually.of_forall fun _ ↦ by simp [measurePairing_zero_measure],
    by rw [hdyn]; exact martingale_zero ℝ ℱ P, ?_⟩
  simp only [FiniteMeasure.toMeasure_zero]; rw [hdyn, hqv]; exact isPredictableQuadVar_zero ℱ P

/-- Positive witness: the constant single-atom Dirac process $\eta_t \equiv \delta_0$ solves the
microscopic $(1, 1)$ population martingale problem when $\gamma \equiv 0$ and $F \equiv 0$. -/
theorem isPopulationMartingaleSolution_dirac_zero_rates [IsProbabilityMeasure P] :
    IsPopulationMartingaleSolution ℱ P
      (fun _ : Ω ↦ (⟨Measure.dirac 0, inferInstance⟩ : FiniteMeasure (EuclideanSpace ℝ (Fin d))))
      b C r (fun _ _ ↦ 0) (fun _ _ ↦ 0) ρ_r ρ_γ ρ_F 1 1
      (fun _ _ ↦
        (⟨Measure.dirac 0, inferInstance⟩ : FiniteMeasure (EuclideanSpace ℝ (Fin d)))) := by
  let δ₀ : FiniteMeasure (EuclideanSpace ℝ (Fin d)) := ⟨Measure.dirac 0, inferInstance⟩
  let η : ℝ≥0 → Ω → FiniteMeasure (EuclideanSpace ℝ (Fin d)) := fun _ _ ↦ δ₀
  refine ⟨inferInstance, zero_lt_one, Filter.Eventually.of_forall fun _ ↦ by
      simpa [δ₀] using MeasureTheory.isScaledAtomicMeasure_inv_smul_dirac
        zero_lt_one (0 : EuclideanSpace ℝ (Fin d)),
    Filter.Eventually.of_forall fun _ ↦ rfl, fun _ ↦ continuous_const.isCadlag, fun f _ ↦ ?_⟩
  have hdrift : ∀ ν : Measure (EuclideanSpace ℝ (Fin d)),
      populationDriftIntegrand b C r (fun _ _ ↦ 0) (fun _ _ ↦ 0) ρ_r ρ_γ ρ_F 1 f ν = 0 :=
    fun ν ↦ by ext x; simp [populationDriftIntegrand_apply, kernelDensityEval_apply]
  have hpre : ∀ ν : Measure (EuclideanSpace ℝ (Fin d)),
      populationPreQuadVarIntegrand b C r (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        ρ_r ρ_γ ρ_F 1 1 f ν = 0 := fun ν ↦ by
    ext x; simp [populationPreQuadVarIntegrand_apply, effectiveDeathRate_apply,
      kernelDensityEval_apply]
  have hdyn : dynkinProcess (fun _ ν ↦ measurePairing
      (populationDriftIntegrand b C r (fun _ _ ↦ 0) (fun _ _ ↦ 0) ρ_r ρ_γ ρ_F 1 f ν.toMeasure)
      ν.toMeasure) η (fun ν ↦ measurePairing f ν.toMeasure) = 0 := by
    ext t ω; simp [η, dynkinProcess_apply, hdrift, measurePairing_apply]
  have hqv : (fun (t : ℝ≥0) (_ : Ω) ↦ ∫ s in Ioc (0 : ℝ≥0) t, measurePairing
      (populationPreQuadVarIntegrand b C r (fun _ _ ↦ 0) (fun _ _ ↦ 0) ρ_r ρ_γ ρ_F 1 1 f
        δ₀.toMeasure) δ₀.toMeasure ∂nnvolume) = 0 := by
    ext t ω; simp [hpre, measurePairing_apply]
  refine ⟨fun t ↦ Filter.Eventually.of_forall fun _ ↦ by simp [hdrift, measurePairing_apply],
    by rw [hdyn]; exact martingale_zero ℝ ℱ P, ?_⟩
  dsimp only; rw [hdyn, hqv]; exact isPredictableQuadVar_zero ℱ P

/-- Negative witness: $N = 0$ violates `IsPopulationMartingaleSolution`. -/
theorem not_isPopulationMartingaleSolution_zero_N
    (η₀ : Ω → FiniteMeasure (EuclideanSpace ℝ (Fin d)))
    (η : ℝ≥0 → Ω → FiniteMeasure (EuclideanSpace ℝ (Fin d))) :
    ¬ IsPopulationMartingaleSolution ℱ P η₀ b C r γ F ρ_r ρ_γ ρ_F θ 0 η := fun h ↦ by
  have : IsProbabilityMeasure P := h.1
  obtain ⟨_, hω⟩ := h.2.2.1.exists
  exact lt_irrefl 0 ((MeasureTheory.isScaledAtomicMeasure_iff 0 _).mp hω).1

/-- Function-level definitional equality for
`ProbabilityTheory.IsLimitingPopulationMartingaleSolution`. -/
theorem isLimitingPopulationMartingaleSolution_def
    (η₀ : Ω → FiniteMeasure (EuclideanSpace ℝ (Fin d))) :
    IsLimitingPopulationMartingaleSolution ℱ P η₀ b C r γ F ρ_r ρ_γ ρ_F α =
      fun η ↦ IsProbabilityMeasure P ∧ 0 ≤ α ∧ (∀ᵐ ω ∂P, η 0 ω = η₀ ω) ∧
        (∀ ω, IsCadlag (fun t ↦ η t ω)) ∧
        ∀ f, IsBoundedSmooth f →
          (∀ t : ℝ≥0, ∀ᵐ ω ∂P, IntervalIntegrable (fun s : ℝ ↦ measurePairing
            (limitingPopulationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F f (η s.toNNReal ω).toMeasure)
            (η s.toNNReal ω).toMeasure) volume 0 (t : ℝ)) ∧
          Martingale (dynkinProcess (fun _ ν ↦ measurePairing
            (limitingPopulationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F f ν.toMeasure) ν.toMeasure)
            η (fun ν ↦ measurePairing f ν.toMeasure)) ℱ P ∧
          IsPredictableQuadVar ℱ P (dynkinProcess (fun _ ν ↦ measurePairing
            (limitingPopulationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F f ν.toMeasure) ν.toMeasure)
            η (fun ν ↦ measurePairing f ν.toMeasure)) (fun t ω ↦ ∫ s in Ioc (0 : ℝ≥0) t,
            measurePairing (limitingPopulationQuadVarIntegrand r γ ρ_r ρ_γ α f (η s ω).toMeasure)
              (η s ω).toMeasure ∂nnvolume) := by rfl

/-- Logical characterization of `ProbabilityTheory.IsLimitingPopulationMartingaleSolution`. -/
@[simp, grind =]
theorem isLimitingPopulationMartingaleSolution_iff
    (η₀ : Ω → FiniteMeasure (EuclideanSpace ℝ (Fin d)))
    (η : ℝ≥0 → Ω → FiniteMeasure (EuclideanSpace ℝ (Fin d))) :
    IsLimitingPopulationMartingaleSolution ℱ P η₀ b C r γ F ρ_r ρ_γ ρ_F α η ↔
      IsProbabilityMeasure P ∧ 0 ≤ α ∧ (∀ᵐ ω ∂P, η 0 ω = η₀ ω) ∧
        (∀ ω, IsCadlag (fun t ↦ η t ω)) ∧
        ∀ f, IsBoundedSmooth f →
          (∀ t : ℝ≥0, ∀ᵐ ω ∂P, IntervalIntegrable (fun s : ℝ ↦ measurePairing
            (limitingPopulationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F f (η s.toNNReal ω).toMeasure)
            (η s.toNNReal ω).toMeasure) volume 0 (t : ℝ)) ∧
          Martingale (dynkinProcess (fun _ ν ↦ measurePairing
            (limitingPopulationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F f ν.toMeasure) ν.toMeasure)
            η (fun ν ↦ measurePairing f ν.toMeasure)) ℱ P ∧
          IsPredictableQuadVar ℱ P (dynkinProcess (fun _ ν ↦ measurePairing
            (limitingPopulationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F f ν.toMeasure) ν.toMeasure)
            η (fun ν ↦ measurePairing f ν.toMeasure)) (fun t ω ↦ ∫ s in Ioc (0 : ℝ≥0) t,
            measurePairing (limitingPopulationQuadVarIntegrand r γ ρ_r ρ_γ α f (η s ω).toMeasure)
              (η s ω).toMeasure ∂nnvolume) := by rfl

/-- Almost-sure Lebesgue integrability on `[0, t]` of the limiting drift pairing from
`ProbabilityTheory.IsLimitingPopulationMartingaleSolution`. -/
theorem IsLimitingPopulationMartingaleSolution.integrableOn_Icc
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {η₀ : Ω → FiniteMeasure (EuclideanSpace ℝ (Fin d))}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {r γ F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ρ_r ρ_γ ρ_F : EuclideanSpace ℝ (Fin d) → ℝ}
    {α : ℝ} {η : ℝ≥0 → Ω → FiniteMeasure (EuclideanSpace ℝ (Fin d))}
    (hη : IsLimitingPopulationMartingaleSolution ℱ P η₀ b C r γ F ρ_r ρ_γ ρ_F α η)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedSmooth f) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ measurePairing
      (limitingPopulationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F f (η s.toNNReal ω).toMeasure)
      (η s.toNNReal ω).toMeasure) (Icc 0 (t : ℝ)) volume :=
  ((hη.2.2.2.2 f hf).1 t).mono fun _ hω ↦
    (intervalIntegrable_zero_coe_iff_integrableOn_Icc _ t).mp hω

/-- Positive witness: the identically zero finite-measure process solves the limiting martingale
problem for any $\alpha \ge 0$ from initial measure $\eta_0 = 0$. -/
theorem isLimitingPopulationMartingaleSolution_zero [IsProbabilityMeasure P]
    {α : ℝ} (hα : 0 ≤ α) :
    IsLimitingPopulationMartingaleSolution ℱ P 0 b C r γ F ρ_r ρ_γ ρ_F α
      (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : FiniteMeasure (EuclideanSpace ℝ (Fin d)))) := by
  refine ⟨inferInstance, hα, Filter.Eventually.of_forall fun _ ↦ rfl,
    fun _ ↦ continuous_const.isCadlag, fun f _ ↦ ?_⟩
  have hdyn : dynkinProcess (fun _ ν ↦ measurePairing
      (limitingPopulationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F f ν.toMeasure) ν.toMeasure)
      (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : FiniteMeasure (EuclideanSpace ℝ (Fin d))))
      (fun ν ↦ measurePairing f ν.toMeasure) = 0 := by
    ext t ω; simp [dynkinProcess_apply, FiniteMeasure.toMeasure_zero, measurePairing_zero_measure]
  have hqv : (fun (t : ℝ≥0) (_ : Ω) ↦ ∫ s in Ioc (0 : ℝ≥0) t,
      measurePairing (limitingPopulationQuadVarIntegrand r γ ρ_r ρ_γ α f 0) 0 ∂nnvolume) = 0 := by
    ext t ω; simp [measurePairing_zero_measure]
  refine ⟨fun t ↦ Filter.Eventually.of_forall fun _ ↦ by simp [measurePairing_zero_measure],
    by rw [hdyn]; exact martingale_zero ℝ ℱ P, ?_⟩
  simp only [FiniteMeasure.toMeasure_zero]; rw [hdyn, hqv]; exact isPredictableQuadVar_zero ℱ P

/-- Negative witness: $\alpha < 0$ violates `IsLimitingPopulationMartingaleSolution`. -/
theorem not_isLimitingPopulationMartingaleSolution_neg_alpha {α : ℝ} (hα : α < 0)
    (η₀ : Ω → FiniteMeasure (EuclideanSpace ℝ (Fin d)))
    (η : ℝ≥0 → Ω → FiniteMeasure (EuclideanSpace ℝ (Fin d))) :
    ¬ IsLimitingPopulationMartingaleSolution ℱ P η₀ b C r γ F ρ_r ρ_γ ρ_F α η :=
  fun h ↦ not_le_of_gt hα h.2.1

/-- Function-level definitional equality for `ProbabilityTheory.IsWeakNonlocalPDESolution`. -/
theorem isWeakNonlocalPDESolution_def
    (η₀ : FiniteMeasure (EuclideanSpace ℝ (Fin d))) :
    IsWeakNonlocalPDESolution η₀ b C r γ F ρ_r ρ_γ ρ_F =
      fun η ↦ η 0 = η₀ ∧
        ∀ f, IsBoundedSmooth f →
          ContinuousWithinAt (fun t : ℝ ↦ measurePairing f (η t).toMeasure) (Ici 0) 0 ∧
          ∀ t : ℝ, 0 < t →
            HasDerivAt (fun s : ℝ ↦ measurePairing f (η s).toMeasure)
              (measurePairing
                (limitingPopulationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F f (η t).toMeasure)
                (η t).toMeasure) t := by rfl

/-- Logical characterization of `ProbabilityTheory.IsWeakNonlocalPDESolution`. -/
@[simp, grind =]
theorem isWeakNonlocalPDESolution_iff
    (η₀ : FiniteMeasure (EuclideanSpace ℝ (Fin d)))
    (η : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin d))) :
    IsWeakNonlocalPDESolution η₀ b C r γ F ρ_r ρ_γ ρ_F η ↔
      η 0 = η₀ ∧
        ∀ f, IsBoundedSmooth f →
          ContinuousWithinAt (fun t : ℝ ↦ measurePairing f (η t).toMeasure) (Ici 0) 0 ∧
          ∀ t : ℝ, 0 < t →
            HasDerivAt (fun s : ℝ ↦ measurePairing f (η s).toMeasure)
              (measurePairing
                (limitingPopulationDriftIntegrand b C r γ F ρ_r ρ_γ ρ_F f (η t).toMeasure)
                (η t).toMeasure) t := by rfl

/-- Positive witness: the identically zero finite-measure flow is a weak nonlocal PDE solution
from $\eta_0 = 0$. -/
theorem isWeakNonlocalPDESolution_zero :
    IsWeakNonlocalPDESolution (0 : FiniteMeasure (EuclideanSpace ℝ (Fin d)))
      b C r γ F ρ_r ρ_γ ρ_F
      (fun _ : ℝ ↦ (0 : FiniteMeasure (EuclideanSpace ℝ (Fin d)))) := by
  refine ⟨rfl, fun f _ ↦ ?_⟩
  simp only [FiniteMeasure.toMeasure_zero, measurePairing_zero_measure]
  exact ⟨continuousWithinAt_const, fun t _ ↦ hasDerivAt_const t 0⟩

/-- Positive witness: the constant single-atom Dirac flow $\eta_t \equiv \delta_0$ is a weak
nonlocal PDE solution when $\gamma \equiv 0$ and $F \equiv 0$. -/
theorem isWeakNonlocalPDESolution_dirac_zero_rates :
    IsWeakNonlocalPDESolution
      (⟨Measure.dirac 0, inferInstance⟩ : FiniteMeasure (EuclideanSpace ℝ (Fin d)))
      b C r (fun _ _ ↦ 0) (fun _ _ ↦ 0) ρ_r ρ_γ ρ_F
      (fun _ : ℝ ↦
        (⟨Measure.dirac 0, inferInstance⟩ : FiniteMeasure (EuclideanSpace ℝ (Fin d)))) := by
  refine ⟨rfl, fun f _ ↦ ⟨continuousWithinAt_const, fun t _ ↦ ?_⟩⟩
  have hdr : limitingPopulationDriftIntegrand b C r (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      ρ_r ρ_γ ρ_F f (Measure.dirac 0) = 0 := by
    ext x; simp [limitingPopulationDriftIntegrand_apply, kernelDensityEval_apply]
  simpa [hdr, measurePairing_apply] using
    hasDerivAt_const t (measurePairing f (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))))

/-- Negative witness: a constant Dirac measure flow $\eta_t \equiv \delta_0$ does not solve the
nonlocal PDE when $F \equiv 1$
(since $\frac{\mathrm{d}}{\mathrm{d}t}\langle 1, \delta_0\rangle = 0 \ne 1$). -/
theorem not_isWeakNonlocalPDESolution_const_dirac (d : ℕ)
    (ρ_r ρ_γ ρ_F : EuclideanSpace ℝ (Fin d) → ℝ) :
    ¬ IsWeakNonlocalPDESolution
      (⟨Measure.dirac (0 : EuclideanSpace ℝ (Fin d)), inferInstance⟩ :
        FiniteMeasure (EuclideanSpace ℝ (Fin d)))
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) ρ_r ρ_γ ρ_F
      (fun _ : ℝ ↦
        (⟨Measure.dirac 0, inferInstance⟩ : FiniteMeasure (EuclideanSpace ℝ (Fin d)))) := fun h ↦ by
  have hd := (h.2 (fun _ ↦ 1) (isBoundedSmooth_const 1)).2 1 zero_lt_one
  have hop : limitingPopulationDriftIntegrand (fun _ ↦ 0) (fun _ ↦ 1)
      (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) ρ_r ρ_γ ρ_F
      (fun _ ↦ (1 : ℝ)) (Measure.dirac 0) = fun _ ↦ 1 := by
    have hp : ∀ j : Fin d, euclidPartial j (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) = 0 :=
      fun j ↦ funext fun y ↦ euclidPartial_const j 1 y
    ext x; simp [limitingPopulationDriftIntegrand_apply, ellipticDispersalOp_apply, hp]
  have hconst : (fun _ : ℝ ↦
      measurePairing (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
        (Measure.dirac (0 : EuclideanSpace ℝ (Fin d)))) = fun _ ↦ 1 := by ext; simp
  have hd' : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 1 1 := by
    simpa [hop, measurePairing_dirac, hconst] using hd
  exact zero_ne_one ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).unique hd')

end SolutionAPI

end ProbabilityTheory
