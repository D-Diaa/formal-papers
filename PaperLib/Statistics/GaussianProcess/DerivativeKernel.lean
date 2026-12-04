module

public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import PaperLib.Statistics.GaussianProcess.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.SchurComplement
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Derivative Reproducing Kernels and Partial-Observation Conditioning

Joint value-gradient matrix kernels on Euclidean space `EuclideanSpace ℝ ι`, value-selection
projections for partial function-value conditioning, derivative-GP posterior predictors, Gaussian
square-root sampling, and counterexamples showing that off-diagonal partial-derivative transposition
breaks positive semidefiniteness and inverts posterior gradient signs:

1. **Joint value-gradient kernel & predictors (`ProbabilityTheory.derivKernelBlock`,
   `ProbabilityTheory.derivKernelGram`, `ProbabilityTheory.derivValueProj`,
   `ProbabilityTheory.derivGPMean`, `ProbabilityTheory.derivGPCov`)**: block matrix kernel
   $k_{\mathrm{d}}(z_a, z_b) \in \mathbb{R}^{(\{0\} \sqcup \iota) \times (\{0\} \sqcup \iota)}$
   assembling $k$, first partial derivatives $D_2 k$, $D_1 k$, and mixed second partial
   derivatives $D_1 D_2 k$, together with the value-only selection matrix $P_\delta$ and the
   partial-observation posterior mean $\mu_{\mathrm{d}}$ and covariance $\Sigma_{\mathrm{d}}$.
2. **Symmetry, block positive semidefiniteness & consistency**: transpose symmetry
   $k_{\mathrm{d}}(z_a, z_b)^\top = k_{\mathrm{d}}(z_b, z_a)$, positive semidefiniteness of
   $K_{\mathrm{d}}(Z_\star, Z_\star)$ via finite-difference limits and double mean-value
   theorem, positive semidefiniteness of $\Sigma_{\mathrm{d}}(Z_\star, Z_\star)$ via
   generalized Schur complements, exact value-projection recovery of `gpRegBatchMean` and
   `gpRegBatchCov`, exact equality of `derivGPMean` derivative components with `fderiv` of
   `gpRegMean`, and pushforward laws of Gaussian square-root samples.
3. **Swapped-derivative failure & non-vacuity**: `ProbabilityTheory.derivKernelBlockSwap` fails
   positive semidefiniteness even for $C^\infty$ strictly positive-definite kernels on
   `EuclideanSpace ℝ (Fin 1)` and flips the sign of posterior mean gradients on `rbfKernel (1 / 2)`.

## Main declarations

* `ProbabilityTheory.derivKernelBlock`, `ProbabilityTheory.derivKernelGram`,
  `ProbabilityTheory.derivValueProj`, `ProbabilityTheory.derivGPMean`,
  `ProbabilityTheory.derivGPCov`.
* `ProbabilityTheory.derivKernelBlock_transpose`, `ProbabilityTheory.derivKernelGram_transpose`,
  `ProbabilityTheory.posSemidef_derivKernelGram`, `ProbabilityTheory.posSemidef_derivGPCov`.
* `ProbabilityTheory.transpose_derivValueProj_mul_derivKernelGram_mul`,
  `ProbabilityTheory.transpose_derivValueProj_mul_derivGPMean`,
  `ProbabilityTheory.transpose_derivValueProj_mul_derivGPCov_mul`,
  `ProbabilityTheory.fderiv_gpRegMean_apply_single`,
  `ProbabilityTheory.hasLaw_derivGPSqrtSample`,
  `ProbabilityTheory.hasLaw_valueProj_derivGPSqrtSample`.
* `ProbabilityTheory.derivKernelBlockSwap`, `ProbabilityTheory.derivKernelGramSwap`,
  `ProbabilityTheory.derivGPMeanSwap`, `ProbabilityTheory.isStrictlyPosDef_rbfKernel_finOne`,
  `ProbabilityTheory.exists_not_posSemidef_derivKernelGramSwap`,
  `ProbabilityTheory.derivGPMeanSwap_eq_neg_fderiv_rbfKernel`,
  `ProbabilityTheory.exists_nontrivial_derivGPCov_finTwo`.
-/

public section

open Matrix MeasureTheory Filter InnerProductSpace
open scoped MatrixOrder RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Derivative kernel blocks, value-selection matrices, and derivative-GP predictors -/

section DerivativeKernelDefs

variable {ι : Type*}

/-- Joint value-gradient matrix kernel block
$k_{\mathrm{d}}(z_a, z_b) \in \mathbb{R}^{(\{0\} \sqcup \iota) \times (\{0\} \sqcup \iota)}$ on
`EuclideanSpace ℝ ι`: value entry $k(z_a, z_b)$, first partial derivatives $D_2 k(z_a, z_b)$ and
$D_1 k(z_a, z_b)$, and mixed second partial derivatives $D_1 D_2 k(z_a, z_b)$. -/
@[expose]
noncomputable def derivKernelBlock [DecidableEq ι]
    (k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (zₐ z_b : EuclideanSpace ℝ ι) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
  Matrix.of fun α β ↦ match α, β with
    | Sum.inl (), Sum.inl () => k zₐ z_b
    | Sum.inl (), Sum.inr j =>
        fderiv ℝ (fun z ↦ k zₐ z) z_b (EuclideanSpace.single j 1)
    | Sum.inr i, Sum.inl () =>
        fderiv ℝ (fun z ↦ k z z_b) zₐ (EuclideanSpace.single i 1)
    | Sum.inr i, Sum.inr j =>
        fderiv ℝ (fun zₐ' ↦ fderiv ℝ (fun z_b' ↦ k zₐ' z_b') z_b (EuclideanSpace.single j 1))
          zₐ (EuclideanSpace.single i 1)

/-- Unfolding identity for `ProbabilityTheory.derivKernelBlock`. -/
theorem derivKernelBlock_def [DecidableEq ι]
    (k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (zₐ z_b : EuclideanSpace ℝ ι) :
    derivKernelBlock k zₐ z_b = Matrix.of fun α β ↦ match α, β with
      | Sum.inl (), Sum.inl () => k zₐ z_b
      | Sum.inl (), Sum.inr j =>
          fderiv ℝ (fun z ↦ k zₐ z) z_b (EuclideanSpace.single j 1)
      | Sum.inr i, Sum.inl () =>
          fderiv ℝ (fun z ↦ k z z_b) zₐ (EuclideanSpace.single i 1)
      | Sum.inr i, Sum.inr j =>
          fderiv ℝ (fun zₐ' ↦ fderiv ℝ (fun z_b' ↦ k zₐ' z_b') z_b (EuclideanSpace.single j 1))
            zₐ (EuclideanSpace.single i 1) := rfl

/-- Value-value entry of `ProbabilityTheory.derivKernelBlock`. -/
@[simp, grind =]
lemma derivKernelBlock_inl_inl [DecidableEq ι]
    (k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (zₐ z_b : EuclideanSpace ℝ ι) :
    derivKernelBlock k zₐ z_b (Sum.inl ()) (Sum.inl ()) = k zₐ z_b := rfl

/-- Value-gradient cross entry of `ProbabilityTheory.derivKernelBlock`. -/
@[simp, grind =]
lemma derivKernelBlock_inl_inr [DecidableEq ι]
    (k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (zₐ z_b : EuclideanSpace ℝ ι) (j : ι) :
    derivKernelBlock k zₐ z_b (Sum.inl ()) (Sum.inr j) =
      fderiv ℝ (fun z ↦ k zₐ z) z_b (EuclideanSpace.single j 1) := rfl

/-- Gradient-value cross entry of `ProbabilityTheory.derivKernelBlock`. -/
@[simp, grind =]
lemma derivKernelBlock_inr_inl [DecidableEq ι]
    (k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (zₐ z_b : EuclideanSpace ℝ ι) (i : ι) :
    derivKernelBlock k zₐ z_b (Sum.inr i) (Sum.inl ()) =
      fderiv ℝ (fun z ↦ k z z_b) zₐ (EuclideanSpace.single i 1) := rfl

/-- Mixed second-derivative entry of `ProbabilityTheory.derivKernelBlock`. -/
@[simp, grind =]
lemma derivKernelBlock_inr_inr [DecidableEq ι]
    (k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (zₐ z_b : EuclideanSpace ℝ ι) (i j : ι) :
    derivKernelBlock k zₐ z_b (Sum.inr i) (Sum.inr j) =
      fderiv ℝ (fun zₐ' ↦ fderiv ℝ (fun z_b' ↦ k zₐ' z_b') z_b (EuclideanSpace.single j 1))
        zₐ (EuclideanSpace.single i 1) := rfl

/-- Flattened block Gram matrix $K_{\mathrm{d}}(Z, Z')$ of `derivKernelBlock` evaluations on
batches `Z : κ → EuclideanSpace ℝ ι` and `Z' : ν → EuclideanSpace ℝ ι`. -/
@[expose]
noncomputable def derivKernelGram [DecidableEq ι] {κ ν : Type*}
    (k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (Z : κ → EuclideanSpace ℝ ι) (Z' : ν → EuclideanSpace ℝ ι) :
    Matrix (κ × (Unit ⊕ ι)) (ν × (Unit ⊕ ι)) ℝ :=
  Matrix.of fun r s ↦ derivKernelBlock k (Z r.1) (Z' s.1) r.2 s.2

/-- Unfolding identity for `ProbabilityTheory.derivKernelGram`. -/
theorem derivKernelGram_def [DecidableEq ι] {κ ν : Type*}
    (k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (Z : κ → EuclideanSpace ℝ ι) (Z' : ν → EuclideanSpace ℝ ι) :
    derivKernelGram k Z Z' = Matrix.of fun r s ↦ derivKernelBlock k (Z r.1) (Z' s.1) r.2 s.2 := rfl

/-- Entrywise evaluation of `ProbabilityTheory.derivKernelGram`. -/
@[simp, grind =]
lemma derivKernelGram_apply [DecidableEq ι] {κ ν : Type*}
    (k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (Z : κ → EuclideanSpace ℝ ι) (Z' : ν → EuclideanSpace ℝ ι)
    (r : κ × (Unit ⊕ ι)) (s : ν × (Unit ⊕ ι)) :
    derivKernelGram k Z Z' r s = derivKernelBlock k (Z r.1) (Z' s.1) r.2 s.2 := rfl

/-- Value-selection projection matrix $P_\delta \in \mathbb{R}^{(\delta \times (\{0\} \sqcup \iota))
\times \delta}$ picking out the function-value coordinates `Sum.inl ()` for each batch index. -/
@[expose]
def derivValueProj (ι δ : Type*) [DecidableEq δ] : Matrix (δ × (Unit ⊕ ι)) δ ℝ :=
  Matrix.of fun r s ↦ match r.2 with
    | Sum.inl () => if r.1 = s then (1 : ℝ) else 0
    | Sum.inr _ => 0

/-- Unfolding identity for `ProbabilityTheory.derivValueProj`. -/
theorem derivValueProj_def (ι δ : Type*) [DecidableEq δ] :
    derivValueProj ι δ = Matrix.of fun r s ↦ match r.2 with
      | Sum.inl () => if r.1 = s then (1 : ℝ) else 0
      | Sum.inr _ => 0 := rfl

/-- Value-row evaluation of `ProbabilityTheory.derivValueProj`. -/
@[simp, grind =]
lemma derivValueProj_inl (ι : Type*) {δ : Type*} [DecidableEq δ] (r s : δ) :
    derivValueProj ι δ (r, Sum.inl ()) s = if r = s then (1 : ℝ) else 0 := rfl

/-- Derivative-row evaluation of `ProbabilityTheory.derivValueProj`. -/
@[simp, grind =]
lemma derivValueProj_inr (ι : Type*) {δ : Type*} [DecidableEq δ] (r s : δ) (i : ι) :
    derivValueProj ι δ (r, Sum.inr i) s = 0 := rfl

/-- Derivative-GP posterior mean $\mu_{\mathrm{d}}(Z_\star) = K_{\mathrm{d}}(Z_\star, Z) P_\delta
\tilde{K}_{ZZ}^{-1} Y$ conditioned on value-only observations $(Z, Y)$. -/
@[expose]
noncomputable def derivGPMean [Fintype ι] [DecidableEq ι] {δ κ : Type*} [Fintype δ] [DecidableEq δ]
    (k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (Z : δ → EuclideanSpace ℝ ι) (lam : ℝ) (Y : δ → ℝ)
    (Z' : κ → EuclideanSpace ℝ ι) : (κ × (Unit ⊕ ι)) → ℝ :=
  (derivKernelGram k Z' Z * derivValueProj ι δ) *ᵥ ((regKernelGram k Z lam)⁻¹ *ᵥ Y)

/-- Unfolding identity for `ProbabilityTheory.derivGPMean`. -/
theorem derivGPMean_def [Fintype ι] [DecidableEq ι] {δ κ : Type*} [Fintype δ] [DecidableEq δ]
    (k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (Z : δ → EuclideanSpace ℝ ι) (lam : ℝ) (Y : δ → ℝ)
    (Z' : κ → EuclideanSpace ℝ ι) :
    derivGPMean k Z lam Y Z' =
      (derivKernelGram k Z' Z * derivValueProj ι δ) *ᵥ ((regKernelGram k Z lam)⁻¹ *ᵥ Y) := rfl

/-- Derivative-GP posterior covariance
$\Sigma_{\mathrm{d}}(Z_1, Z_2) = K_{\mathrm{d}}(Z_1, Z_2) - K_{\mathrm{d}}(Z_1, Z) P_\delta
\tilde{K}_{ZZ}^{-1} P_\delta^\top K_{\mathrm{d}}(Z, Z_2)$. -/
@[expose]
noncomputable def derivGPCov [Fintype ι] [DecidableEq ι] {δ κ ν : Type*} [Fintype δ]
    [DecidableEq δ] (k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (Z : δ → EuclideanSpace ℝ ι) (lam : ℝ)
    (Z₁ : κ → EuclideanSpace ℝ ι) (Z₂ : ν → EuclideanSpace ℝ ι) :
    Matrix (κ × (Unit ⊕ ι)) (ν × (Unit ⊕ ι)) ℝ :=
  derivKernelGram k Z₁ Z₂ -
    (derivKernelGram k Z₁ Z * derivValueProj ι δ) * (regKernelGram k Z lam)⁻¹ *
      ((derivValueProj ι δ)ᵀ * derivKernelGram k Z Z₂)

/-- Unfolding identity for `ProbabilityTheory.derivGPCov`. -/
theorem derivGPCov_def [Fintype ι] [DecidableEq ι] {δ κ ν : Type*} [Fintype δ] [DecidableEq δ]
    (k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (Z : δ → EuclideanSpace ℝ ι) (lam : ℝ)
    (Z₁ : κ → EuclideanSpace ℝ ι) (Z₂ : ν → EuclideanSpace ℝ ι) :
    derivGPCov k Z lam Z₁ Z₂ = derivKernelGram k Z₁ Z₂ -
      (derivKernelGram k Z₁ Z * derivValueProj ι δ) * (regKernelGram k Z lam)⁻¹ *
        ((derivValueProj ι δ)ᵀ * derivKernelGram k Z Z₂) := rfl

/-- Off-diagonally swapped derivative kernel block $k_{\mathrm{d}}^{\mathrm{swap}}(z_a, z_b)$
putting $D_1 k$ in the upper-right and $D_2 k^\top$ in the lower-left. -/
@[expose]
noncomputable def derivKernelBlockSwap [DecidableEq ι]
    (k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (zₐ z_b : EuclideanSpace ℝ ι) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
  Matrix.of fun α β ↦ match α, β with
    | Sum.inl (), Sum.inl () => k zₐ z_b
    | Sum.inl (), Sum.inr j =>
        fderiv ℝ (fun z ↦ k z z_b) zₐ (EuclideanSpace.single j 1)
    | Sum.inr i, Sum.inl () =>
        fderiv ℝ (fun z ↦ k zₐ z) z_b (EuclideanSpace.single i 1)
    | Sum.inr i, Sum.inr j =>
        fderiv ℝ (fun zₐ' ↦ fderiv ℝ (fun z_b' ↦ k zₐ' z_b') z_b (EuclideanSpace.single j 1))
          zₐ (EuclideanSpace.single i 1)

/-- Unfolding identity for `ProbabilityTheory.derivKernelBlockSwap`. -/
theorem derivKernelBlockSwap_def [DecidableEq ι]
    (k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (zₐ z_b : EuclideanSpace ℝ ι) :
    derivKernelBlockSwap k zₐ z_b = Matrix.of fun α β ↦ match α, β with
      | Sum.inl (), Sum.inl () => k zₐ z_b
      | Sum.inl (), Sum.inr j =>
          fderiv ℝ (fun z ↦ k z z_b) zₐ (EuclideanSpace.single j 1)
      | Sum.inr i, Sum.inl () =>
          fderiv ℝ (fun z ↦ k zₐ z) z_b (EuclideanSpace.single i 1)
      | Sum.inr i, Sum.inr j =>
          fderiv ℝ (fun zₐ' ↦ fderiv ℝ (fun z_b' ↦ k zₐ' z_b') z_b (EuclideanSpace.single j 1))
            zₐ (EuclideanSpace.single i 1) := rfl

/-- Entrywise evaluation of `ProbabilityTheory.derivKernelBlockSwap`. -/
@[simp, grind =]
lemma derivKernelBlockSwap_inl_inl [DecidableEq ι]
    (k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ) (zₐ z_b : EuclideanSpace ℝ ι) :
    derivKernelBlockSwap k zₐ z_b (Sum.inl ()) (Sum.inl ()) = k zₐ z_b := rfl

/-- Swapped upper-right entry of `ProbabilityTheory.derivKernelBlockSwap`. -/
@[simp, grind =]
lemma derivKernelBlockSwap_inl_inr [DecidableEq ι]
    (k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (zₐ z_b : EuclideanSpace ℝ ι) (j : ι) :
    derivKernelBlockSwap k zₐ z_b (Sum.inl ()) (Sum.inr j) =
      fderiv ℝ (fun z ↦ k z z_b) zₐ (EuclideanSpace.single j 1) := rfl

/-- Swapped lower-left entry of `ProbabilityTheory.derivKernelBlockSwap`. -/
@[simp, grind =]
lemma derivKernelBlockSwap_inr_inl [DecidableEq ι]
    (k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (zₐ z_b : EuclideanSpace ℝ ι) (i : ι) :
    derivKernelBlockSwap k zₐ z_b (Sum.inr i) (Sum.inl ()) =
      fderiv ℝ (fun z ↦ k zₐ z) z_b (EuclideanSpace.single i 1) := rfl

/-- Second-derivative entry of `ProbabilityTheory.derivKernelBlockSwap`. -/
@[simp, grind =]
lemma derivKernelBlockSwap_inr_inr [DecidableEq ι]
    (k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (zₐ z_b : EuclideanSpace ℝ ι) (i j : ι) :
    derivKernelBlockSwap k zₐ z_b (Sum.inr i) (Sum.inr j) =
      fderiv ℝ (fun zₐ' ↦ fderiv ℝ (fun z_b' ↦ k zₐ' z_b') z_b (EuclideanSpace.single j 1))
        zₐ (EuclideanSpace.single i 1) := rfl

/-- Flattened Gram matrix $K_{\mathrm{d}}^{\mathrm{swap}}(Z, Z')$ associated with
`derivKernelBlockSwap`. -/
@[expose]
noncomputable def derivKernelGramSwap [DecidableEq ι] {κ ν : Type*}
    (k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (Z : κ → EuclideanSpace ℝ ι) (Z' : ν → EuclideanSpace ℝ ι) :
    Matrix (κ × (Unit ⊕ ι)) (ν × (Unit ⊕ ι)) ℝ :=
  Matrix.of fun r s ↦ derivKernelBlockSwap k (Z r.1) (Z' s.1) r.2 s.2

/-- Unfolding identity for `ProbabilityTheory.derivKernelGramSwap`. -/
theorem derivKernelGramSwap_def [DecidableEq ι] {κ ν : Type*}
    (k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (Z : κ → EuclideanSpace ℝ ι) (Z' : ν → EuclideanSpace ℝ ι) :
    derivKernelGramSwap k Z Z' =
      Matrix.of fun r s ↦ derivKernelBlockSwap k (Z r.1) (Z' s.1) r.2 s.2 := rfl

/-- Entrywise evaluation of `ProbabilityTheory.derivKernelGramSwap`. -/
@[simp, grind =]
lemma derivKernelGramSwap_apply [DecidableEq ι] {κ ν : Type*}
    (k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (Z : κ → EuclideanSpace ℝ ι) (Z' : ν → EuclideanSpace ℝ ι)
    (r : κ × (Unit ⊕ ι)) (s : ν × (Unit ⊕ ι)) :
    derivKernelGramSwap k Z Z' r s = derivKernelBlockSwap k (Z r.1) (Z' s.1) r.2 s.2 := rfl

/-- Posterior mean constructed with the swapped block matrix `derivKernelGramSwap`. -/
@[expose]
noncomputable def derivGPMeanSwap [Fintype ι] [DecidableEq ι] {δ κ : Type*}
    [Fintype δ] [DecidableEq δ]
    (k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (Z : δ → EuclideanSpace ℝ ι) (lam : ℝ) (Y : δ → ℝ)
    (Z' : κ → EuclideanSpace ℝ ι) : (κ × (Unit ⊕ ι)) → ℝ :=
  (derivKernelGramSwap k Z' Z * derivValueProj ι δ) *ᵥ ((regKernelGram k Z lam)⁻¹ *ᵥ Y)

/-- Unfolding identity for `ProbabilityTheory.derivGPMeanSwap`. -/
theorem derivGPMeanSwap_def [Fintype ι] [DecidableEq ι] {δ κ : Type*}
    [Fintype δ] [DecidableEq δ]
    (k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (Z : δ → EuclideanSpace ℝ ι) (lam : ℝ) (Y : δ → ℝ)
    (Z' : κ → EuclideanSpace ℝ ι) :
    derivGPMeanSwap k Z lam Y Z' =
      (derivKernelGramSwap k Z' Z * derivValueProj ι δ) *ᵥ
        ((regKernelGram k Z lam)⁻¹ *ᵥ Y) := rfl

end DerivativeKernelDefs

/-! ### Value-projection algebra helpers -/

section ProjHelpers

private lemma mul_derivValueProj_apply {ι α ν : Type*} [Fintype ι] [Fintype ν] [DecidableEq ν]
    (M : Matrix α (ν × (Unit ⊕ ι)) ℝ) (p : α) (s : ν) :
    (M * derivValueProj ι ν) p s = M p (s, Sum.inl ()) := by
  simp only [Matrix.mul_apply]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, derivValueProj_inl, derivValueProj_inr, mul_zero,
    Finset.sum_const_zero, add_zero]
  simp

private lemma transpose_derivValueProj_mul_apply {ι κ β : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (N : Matrix (κ × (Unit ⊕ ι)) β ℝ) (r : κ) (q : β) :
    ((derivValueProj ι κ)ᵀ * N) r q = N (r, Sum.inl ()) q := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, derivValueProj_inl, derivValueProj_inr, zero_mul,
    Finset.sum_const_zero, add_zero]
  simp [eq_comm]

end ProjHelpers

/-! ### Calculus helpers and block positive semidefiniteness -/

section DerivativeConsistency

private lemma fderiv_slice_left_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : E → E → ℝ} (hk_diff : Differentiable ℝ (Function.uncurry k)) (x y v : E) :
    fderiv ℝ (fun z ↦ k z y) x v = fderiv ℝ (Function.uncurry k) (x, y) (v, 0) := by
  have hhas : HasFDerivAt (Function.uncurry k ∘ fun e ↦ (e, y))
      ((fderiv ℝ (Function.uncurry k) (x, y)).comp (ContinuousLinearMap.inl ℝ E E)) x :=
    (hk_diff (x, y)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
  change HasFDerivAt (fun z ↦ k z y) _ x at hhas
  simpa using congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hhas.fderiv

private lemma fderiv_slice_right_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : E → E → ℝ} (hk_diff : Differentiable ℝ (Function.uncurry k)) (x y w : E) :
    fderiv ℝ (fun z ↦ k x z) y w = fderiv ℝ (Function.uncurry k) (x, y) (0, w) := by
  have hhas : HasFDerivAt (Function.uncurry k ∘ fun e ↦ (x, e))
      ((fderiv ℝ (Function.uncurry k) (x, y)).comp (ContinuousLinearMap.inr ℝ E E)) y :=
    (hk_diff (x, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
  change HasFDerivAt (fun z ↦ k x z) _ y at hhas
  simpa using congrArg (fun L : E →L[ℝ] ℝ ↦ L w) hhas.fderiv

private lemma fderiv_snd_slice_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : E → E → ℝ} (hk_cd : ContDiff ℝ 2 (Function.uncurry k)) (x y u v : E) :
    fderiv ℝ (fun x' ↦ fderiv ℝ (fun z ↦ k x' z) y v) x u =
      fderiv ℝ (fderiv ℝ (Function.uncurry k)) (x, y) (u, 0) (0, v) := by
  let F := Function.uncurry k
  have hF_diff : Differentiable ℝ F := hk_cd.differentiable (by decide)
  have hDF_diff : Differentiable ℝ (fderiv ℝ F) :=
    (hk_cd.fderiv_right (m := 1) (by norm_num)).differentiable (by decide)
  let L : (E × E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0, v) : E × E)
  have hfun : (fun x' ↦ fderiv ℝ (fun z ↦ k x' z) y v) =
      fun x' ↦ L (fderiv ℝ F (x', y)) := by
    ext x'
    exact fderiv_slice_right_eq hF_diff x' y v
  have hhas : HasFDerivAt (fun x' ↦ L (fderiv ℝ F (x', y)))
      (L.comp ((fderiv ℝ (fderiv ℝ F) (x, y)).comp (ContinuousLinearMap.inl ℝ E E))) x :=
    L.hasFDerivAt.comp x
      ((hDF_diff (x, y)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y))
  rw [hfun, hhas.fderiv]
  rfl

private lemma fderiv_swap_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : E → E → ℝ} (hk_symm : ∀ a b, k a b = k b a)
    (hk_cd : ContDiff ℝ 2 (Function.uncurry k)) (x y : E) :
    let F := Function.uncurry k
    (∀ a b : E, fderiv ℝ F (x, y) (a, b) = fderiv ℝ F (y, x) (b, a)) ∧
      (∀ p q : E × E, fderiv ℝ (fderiv ℝ F) (x, y) p q =
        fderiv ℝ (fderiv ℝ F) (y, x) (Prod.swap p) (Prod.swap q)) := by
  intro F
  let S : E × E →L[ℝ] E × E := ContinuousLinearMap.prod
    (ContinuousLinearMap.snd ℝ E E) (ContinuousLinearMap.fst ℝ E E)
  have hF_diff : Differentiable ℝ F := hk_cd.differentiable (by decide)
  have hDF_diff : Differentiable ℝ (fderiv ℝ F) :=
    (hk_cd.fderiv_right (m := 1) (by norm_num)).differentiable (by decide)
  have hcomp : F ∘ S = F := by
    ext ⟨a, b⟩
    exact hk_symm b a
  have h1_all : ∀ x' y' a b, fderiv ℝ F (x', y') (a, b) = fderiv ℝ F (y', x') (b, a) := by
    intro x' y' a b
    have hhas : HasFDerivAt (F ∘ S) ((fderiv ℝ F (y', x')).comp S) (x', y') :=
      (hF_diff (y', x')).hasFDerivAt.comp (x', y') S.hasFDerivAt
    have heq := hhas.fderiv
    rw [hcomp] at heq
    simpa [S] using congrArg (fun L : E × E →L[ℝ] ℝ ↦ L (a, b)) heq
  refine ⟨h1_all x y, fun p q ↦ ?_⟩
  let Lq : (E × E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ q
  let LSq : (E × E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Prod.swap q)
  have hfun_eq : (fun z : E × E ↦ Lq (fderiv ℝ F z)) =
      fun z : E × E ↦ LSq (fderiv ℝ F (S z)) := by
    ext ⟨a, b⟩
    exact h1_all a b q.1 q.2
  have hhasL : HasFDerivAt (fun z : E × E ↦ Lq (fderiv ℝ F z))
      (Lq.comp (fderiv ℝ (fderiv ℝ F) (x, y))) (x, y) :=
    Lq.hasFDerivAt.comp (x, y) (hDF_diff (x, y)).hasFDerivAt
  have hhasR : HasFDerivAt (fun z : E × E ↦ LSq (fderiv ℝ F (S z)))
      (LSq.comp ((fderiv ℝ (fderiv ℝ F) (y, x)).comp S)) (x, y) :=
    LSq.hasFDerivAt.comp (x, y) ((hDF_diff (y, x)).hasFDerivAt.comp (x, y) S.hasFDerivAt)
  rw [hfun_eq] at hhasL
  have heq := hhasL.fderiv.symm.trans hhasR.fderiv
  rw [show Prod.swap p = (p.2, p.1) from rfl]
  simpa [Lq, LSq, S] using congrArg (fun L : E × E →L[ℝ] ℝ ↦ L p) heq

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transpose symmetry $k_{\mathrm{d}}(z_a, z_b)^\top = k_{\mathrm{d}}(z_b, z_a)$ for a symmetric
$C^2$ kernel $k$. -/
theorem derivKernelBlock_transpose {k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}
    (hk_symm : ∀ a b, k a b = k b a)
    (hk_cd : ContDiff ℝ 2 (Function.uncurry k))
    (zₐ z_b : EuclideanSpace ℝ ι) :
    (derivKernelBlock k zₐ z_b)ᵀ = derivKernelBlock k z_b zₐ := by
  have hF_diff : Differentiable ℝ (Function.uncurry k) := hk_cd.differentiable (by decide)
  ext α β
  cases α with
  | inl u =>
    cases u
    cases β with
    | inl v =>
      cases v
      simp [hk_symm z_b zₐ]
    | inr j =>
      simp only [Matrix.transpose_apply, derivKernelBlock_inr_inl, derivKernelBlock_inl_inr]
      rw [fderiv_slice_left_eq hF_diff, fderiv_slice_right_eq hF_diff]
      exact (fderiv_swap_symm hk_symm hk_cd zₐ z_b).1 _ _
  | inr i =>
    cases β with
    | inl v =>
      cases v
      simp only [Matrix.transpose_apply, derivKernelBlock_inl_inr, derivKernelBlock_inr_inl]
      rw [fderiv_slice_right_eq hF_diff, fderiv_slice_left_eq hF_diff]
      exact (fderiv_swap_symm hk_symm hk_cd zₐ z_b).1 _ _
    | inr j =>
      simp only [Matrix.transpose_apply, derivKernelBlock_inr_inr]
      rw [fderiv_snd_slice_eq hk_cd, fderiv_snd_slice_eq hk_cd]
      have hsw := (fderiv_swap_symm hk_symm hk_cd zₐ z_b).2
        (EuclideanSpace.single j 1, 0) (0, EuclideanSpace.single i 1)
      have hsymm := (hk_cd.contDiffAt.isSymmSndFDerivAt (x := (z_b, zₐ)) (by simp)).eq
        (0, EuclideanSpace.single j 1) (EuclideanSpace.single i 1, 0)
      exact hsw.trans (by simpa [Prod.swap] using hsymm)

/-- Batch Gram transpose symmetry $(K_{\mathrm{d}}(Z_1, Z_2))^\top = K_{\mathrm{d}}(Z_2, Z_1)$. -/
theorem derivKernelGram_transpose {κ ν : Type*}
    {k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}
    (hk_symm : ∀ a b, k a b = k b a)
    (hk_cd : ContDiff ℝ 2 (Function.uncurry k))
    (Z₁ : κ → EuclideanSpace ℝ ι) (Z₂ : ν → EuclideanSpace ℝ ι) :
    (derivKernelGram k Z₁ Z₂)ᵀ = derivKernelGram k Z₂ Z₁ := by
  ext ⟨r, α⟩ ⟨s, β⟩
  have h := congrFun (congrFun (derivKernelBlock_transpose hk_symm hk_cd (Z₁ s) (Z₂ r)) α) β
  simpa [Matrix.transpose_apply, derivKernelGram_apply] using h

private lemma quadForm_derivKernelGram_eq_fderiv {κ : Type*} [Fintype κ]
    {k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}
    (hk_cd : ContDiff ℝ 2 (Function.uncurry k))
    (Z : κ → EuclideanSpace ℝ ι) (c : (κ × (Unit ⊕ ι)) → ℝ) :
    let F := Function.uncurry k
    let a : κ → ℝ := fun r ↦ c (r, Sum.inl ())
    let v : κ → EuclideanSpace ℝ ι := fun r ↦ ∑ i : ι, c (r, Sum.inr i) • EuclideanSpace.single i 1
    star c ⬝ᵥ (derivKernelGram k Z Z *ᵥ c) =
      ∑ r : κ, ∑ s : κ,
        (a r * a s * F (Z r, Z s) +
          a r * fderiv ℝ F (Z r, Z s) (0, v s) +
          fderiv ℝ F (Z r, Z s) (v r, 0) * a s +
          fderiv ℝ (fderiv ℝ F) (Z r, Z s) (v r, 0) (0, v s)) := by
  intro F a v
  have hF_diff : Differentiable ℝ F := hk_cd.differentiable (by decide)
  have hv_r : ∀ r : κ, (v r, (0 : EuclideanSpace ℝ ι)) =
      ∑ i : ι, c (r, Sum.inr i) • (EuclideanSpace.single i 1, (0 : EuclideanSpace ℝ ι)) := by
    intro r
    change ContinuousLinearMap.inl ℝ _ _ (v r) =
      ∑ i : ι, c (r, Sum.inr i) • ContinuousLinearMap.inl ℝ _ _ (EuclideanSpace.single i 1)
    simp only [v, map_sum, map_smul]
  have hv_s : ∀ s : κ, ((0 : EuclideanSpace ℝ ι), v s) =
      ∑ j : ι, c (s, Sum.inr j) • ((0 : EuclideanSpace ℝ ι), EuclideanSpace.single j 1) := by
    intro s
    change ContinuousLinearMap.inr ℝ _ _ (v s) =
      ∑ j : ι, c (s, Sum.inr j) • ContinuousLinearMap.inr ℝ _ _ (EuclideanSpace.single j 1)
    simp only [v, map_sum, map_smul]
  have h1 : ∀ r s, ∑ j : ι, derivKernelBlock k (Z r) (Z s) (Sum.inl ()) (Sum.inr j) *
      c (s, Sum.inr j) = fderiv ℝ F (Z r, Z s) (0, v s) := fun r s ↦ by
    have heq : ∀ j : ι, derivKernelBlock k (Z r) (Z s) (Sum.inl ()) (Sum.inr j) =
        fderiv ℝ F (Z r, Z s) (0, EuclideanSpace.single j 1) := fun j ↦ by
      rw [derivKernelBlock_inl_inr, fderiv_slice_right_eq hF_diff]
    simp_rw [heq, mul_comm _ (c (s, Sum.inr _)), ← smul_eq_mul, ← map_smul, ← map_sum, ← hv_s]
  have h2 : ∀ r s, ∑ i : ι, c (r, Sum.inr i) *
      derivKernelBlock k (Z r) (Z s) (Sum.inr i) (Sum.inl ()) =
      fderiv ℝ F (Z r, Z s) (v r, 0) := fun r s ↦ by
    have heq : ∀ i : ι, derivKernelBlock k (Z r) (Z s) (Sum.inr i) (Sum.inl ()) =
        fderiv ℝ F (Z r, Z s) (EuclideanSpace.single i 1, 0) := fun i ↦ by
      rw [derivKernelBlock_inr_inl, fderiv_slice_left_eq hF_diff]
    simp_rw [heq, ← smul_eq_mul, ← map_smul, ← map_sum, ← hv_r]
  have h3 : ∀ r s, ∑ i : ι, c (r, Sum.inr i) *
      ∑ j : ι, derivKernelBlock k (Z r) (Z s) (Sum.inr i) (Sum.inr j) * c (s, Sum.inr j) =
      fderiv ℝ (fderiv ℝ F) (Z r, Z s) (v r, 0) (0, v s) := fun r s ↦ by
    have hin : ∀ i : ι,
        ∑ j : ι, derivKernelBlock k (Z r) (Z s) (Sum.inr i) (Sum.inr j) * c (s, Sum.inr j) =
        fderiv ℝ (fderiv ℝ F) (Z r, Z s) (EuclideanSpace.single i 1, 0) (0, v s) := fun i ↦ by
      have heq : ∀ j : ι, derivKernelBlock k (Z r) (Z s) (Sum.inr i) (Sum.inr j) =
          fderiv ℝ (fderiv ℝ F) (Z r, Z s)
            (EuclideanSpace.single i 1, 0) (0, EuclideanSpace.single j 1) := fun j ↦ by
        rw [derivKernelBlock_inr_inr, fderiv_snd_slice_eq hk_cd]
      simp_rw [heq, mul_comm _ (c (s, Sum.inr _)), ← smul_eq_mul, ← map_smul, ← map_sum, ← hv_s]
    simp_rw [hin]
    let Ψ : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (0, v s)).comp (fderiv ℝ (fderiv ℝ F) (Z r, Z s))
    have hΨ : ∀ i : ι, fderiv ℝ (fderiv ℝ F) (Z r, Z s) (EuclideanSpace.single i 1, 0) (0, v s) =
        Ψ (EuclideanSpace.single i 1, 0) := fun _ ↦ rfl
    simp_rw [hΨ, ← smul_eq_mul, ← map_smul, ← map_sum, ← hv_r]
    rfl
  have hsplit : ∀ (f : (κ × (Unit ⊕ ι)) → ℝ),
      ∑ p : κ × (Unit ⊕ ι), f p =
        ∑ r : κ, (f (r, Sum.inl ()) + ∑ i : ι, f (r, Sum.inr i)) := fun f ↦ by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Fintype.sum_sum_type, Finset.univ_unique]
    simp
  rw [dotProduct]
  simp only [Pi.star_apply, star_trivial, Matrix.mulVec, dotProduct, derivKernelGram_apply]
  rw [hsplit]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hr1 : c (r, Sum.inl ()) * ∑ y : κ × (Unit ⊕ ι),
      derivKernelBlock k (Z r) (Z y.1) (Sum.inl ()) y.2 * c y =
      ∑ s : κ, (a r * a s * F (Z r, Z s) + a r * fderiv ℝ F (Z r, Z s) (0, v s)) := by
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [mul_add, h1 r s]
    simp [a, F]; ring
  have hr2 : (∑ i : ι, c (r, Sum.inr i) * ∑ y : κ × (Unit ⊕ ι),
      derivKernelBlock k (Z r) (Z y.1) (Sum.inr i) y.2 * c y) =
      ∑ s : κ, (fderiv ℝ F (Z r, Z s) (v r, 0) * a s +
        fderiv ℝ (fderiv ℝ F) (Z r, Z s) (v r, 0) (0, v s)) := by
    have hinner : ∀ i : ι, (∑ y : κ × (Unit ⊕ ι),
        derivKernelBlock k (Z r) (Z y.1) (Sum.inr i) y.2 * c y) =
        ∑ s : κ, (derivKernelBlock k (Z r) (Z s) (Sum.inr i) (Sum.inl ()) * a s +
          ∑ j : ι, derivKernelBlock k (Z r) (Z s) (Sum.inr i) (Sum.inr j) * c (s, Sum.inr j)) :=
      fun i ↦ by rw [hsplit]
    simp_rw [hinner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, h2 r s]
    · exact h3 r s
  rw [hr1, hr2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

private lemma double_diff_quot_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : E → E → ℝ} (hk_cd : ContDiff ℝ 2 (Function.uncurry k))
    (x y u v : E) :
    Tendsto (fun h : ℝ ↦
      (k (x + h • u) (y + h • v) - k (x + h • u) y - k x (y + h • v) + k x y) / h ^ 2)
      (𝓝[>] (0 : ℝ))
      (𝓝 (fderiv ℝ (fderiv ℝ (Function.uncurry k)) (x, y) (u, 0) (0, v))) := by
  let F := Function.uncurry k
  have hF_diff : Differentiable ℝ F := hk_cd.differentiable (by decide)
  have hDF_diff : Differentiable ℝ (fderiv ℝ F) :=
    (hk_cd.fderiv_right (m := 1) (by norm_num)).differentiable (by decide)
  have hDF_cont : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    (hk_cd.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by decide)
  have hsymm : ∀ p : E × E, fderiv ℝ (fderiv ℝ F) p (0, v) (u, 0) =
      fderiv ℝ (fderiv ℝ F) p (u, 0) (0, v) := fun p ↦
    (hk_cd.contDiffAt.isSymmSndFDerivAt (x := p) (by simp)).eq (0, v) (u, 0)
  let Φ : E × E → ℝ := fun p ↦ fderiv ℝ (fderiv ℝ F) p (u, 0) (0, v)
  have hΦ_cont : Continuous Φ :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0, v) : E × E)).continuous.comp
      (((ContinuousLinearMap.apply ℝ (E × E →L[ℝ] ℝ) ((u, 0) : E × E)).continuous.comp
        hDF_cont)))
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hΦ_cont.continuousAt (x := (x, y))) ε hε
  let M : ℝ := ‖u‖ + ‖v‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨δ / M, div_pos hδ hM, fun h hh_pos hh_dist ↦ ?_⟩
  have hh0 : 0 < h := Set.mem_Ioi.mp hh_pos
  have hh_lt : h < δ / M := by simpa [Real.dist_eq, abs_of_pos hh0] using hh_dist
  let ψ : ℝ → ℝ := fun t ↦ (k (x + t • u) (y + h • v) - k (x + t • u) y) / h
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ
      ((fderiv ℝ F (x + t • u, y + h • v) (u, 0) - fderiv ℝ F (x + t • u, y) (u, 0)) / h) t :=
    fun t ↦ by
    have hline : ∀ y' : E, HasDerivAt (fun s : ℝ ↦ k (x + s • u) y')
        (fderiv ℝ F (x + t • u, y') (u, 0)) t := fun y' ↦ by
      have harg : HasDerivAt (fun s : ℝ ↦ (x + s • u, y')) (u, (0 : E)) t := by
        have hleft : HasDerivAt (fun s : ℝ ↦ x + s • u) u t := by
          simpa using ((hasDerivAt_id t).smul_const u).const_add x
        exact hleft.prodMk (hasDerivAt_const t y')
      exact (hF_diff (x + t • u, y')).hasFDerivAt.comp_hasDerivAt t harg
    exact ((hline (y + h • v)).sub (hline y)).div_const h
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 h) :=
    (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
  obtain ⟨θ₁, hθ₁, hθ₁_eq⟩ := exists_hasDerivAt_eq_slope ψ _ hh0 hψ_cont fun t _ ↦ hψ_deriv t
  let χ : ℝ → ℝ := fun s ↦ fderiv ℝ F (x + θ₁ • u, y + s • v) (u, 0)
  have hχ_deriv : ∀ s : ℝ, HasDerivAt χ
      (fderiv ℝ (fderiv ℝ F) (x + θ₁ • u, y + s • v) (u, 0) (0, v)) s := fun s ↦ by
    have harg : HasDerivAt (fun r : ℝ ↦ (x + θ₁ • u, y + r • v)) ((0 : E), v) s := by
      have hright : HasDerivAt (fun r : ℝ ↦ y + r • v) v s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_add y
      exact (hasDerivAt_const s (x + θ₁ • u)).prodMk hright
    have hDF_r : HasDerivAt (fun r : ℝ ↦ fderiv ℝ F (x + θ₁ • u, y + r • v))
        (fderiv ℝ (fderiv ℝ F) (x + θ₁ • u, y + s • v) (0, v)) s := by
      convert (hDF_diff (x + θ₁ • u, y + s • v)).hasFDerivAt.comp_hasDerivAt s harg using 1
      rfl
    simpa [χ, hsymm] using hDF_r.clm_apply (hasDerivAt_const s ((u, 0) : E × E))
  have hχ_cont : ContinuousOn χ (Set.Icc 0 h) :=
    (fun s _ ↦ (hχ_deriv s).continuousAt.continuousWithinAt)
  obtain ⟨θ₂, hθ₂, hθ₂_eq⟩ := exists_hasDerivAt_eq_slope χ _ hh0 hχ_cont fun s _ ↦ hχ_deriv s
  have hval_eq :
      (k (x + h • u) (y + h • v) - k (x + h • u) y - k x (y + h • v) + k x y) / h ^ 2 =
        Φ (x + θ₁ • u, y + θ₂ • v) := by
    have h1 : (ψ h - ψ 0) / (h - 0) =
        (k (x + h • u) (y + h • v) - k (x + h • u) y - k x (y + h • v) + k x y) / h ^ 2 := by
      simp only [ψ, zero_smul, add_zero, sub_zero]
      field_simp [hh0.ne']
      ring
    have h2 : (χ h - χ 0) / (h - 0) =
        (fderiv ℝ F (x + θ₁ • u, y + h • v) (u, 0) - fderiv ℝ F (x + θ₁ • u, y) (u, 0)) / h := by
      simp [χ]
    rw [← h1, ← hθ₁_eq, ← h2, ← hθ₂_eq]
  rw [hval_eq]
  refine hball ?_
  have hθ₁_abs : |θ₁| < h := by rw [abs_of_pos hθ₁.1]; exact hθ₁.2
  have hθ₂_abs : |θ₂| < h := by rw [abs_of_pos hθ₂.1]; exact hθ₂.2
  rw [dist_eq_norm]
  have hsub : (x + θ₁ • u, y + θ₂ • v) - (x, y) = (θ₁ • u, θ₂ • v) := by ext <;> simp
  rw [hsub]
  calc ‖(θ₁ • u, θ₂ • v)‖
      = max ‖θ₁ • u‖ ‖θ₂ • v‖ := by rw [Prod.norm_def]
    _ = max (|θ₁| * ‖u‖) (|θ₂| * ‖v‖) := by simp [norm_smul]
    _ ≤ h * M := max_le
        (mul_le_mul hθ₁_abs.le le_rfl (norm_nonneg u) hh0.le |>.trans
          (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg v]) hh0.le))
        (mul_le_mul hθ₂_abs.le le_rfl (norm_nonneg v) hh0.le |>.trans
          (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg u]) hh0.le))
    _ < (δ / M) * M := mul_lt_mul_of_pos_right hh_lt hM
    _ = δ := div_mul_cancel₀ δ hM.ne'

/-- **Block positive semidefiniteness of the derivative Gram matrix**: for any positive-semidefinite
$C^2$ kernel $k$ on `EuclideanSpace ℝ ι` and any test batch $Z_\star$, $K_{\mathrm{d}}(Z_\star,
Z_\star)$ is symmetric positive semidefinite. -/
theorem posSemidef_derivKernelGram {κ : Type*} [Finite κ]
    {k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}
    (hk : Matrix.PosSemidef k) (hk_cd : ContDiff ℝ 2 (Function.uncurry k))
    (Z : κ → EuclideanSpace ℝ ι) :
    (derivKernelGram k Z Z).PosSemidef := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  have hk_symm : ∀ a b, k a b = k b a := fun a b ↦ by simpa using hk.isHermitian.apply b a
  have hHerm : (derivKernelGram k Z Z).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact derivKernelGram_transpose hk_symm hk_cd Z Z
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun c ↦ ?_
  let F := Function.uncurry k
  let a : κ → ℝ := fun r ↦ c (r, Sum.inl ())
  let v : κ → EuclideanSpace ℝ ι := fun r ↦ ∑ i : ι, c (r, Sum.inr i) • EuclideanSpace.single i 1
  have hF_diff : Differentiable ℝ F := hk_cd.differentiable (by decide)
  let Q : ℝ → ℝ := fun h ↦ ∑ r : κ, ∑ s : κ,
    (a r * a s * k (Z r) (Z s) +
      a r * ((k (Z r) (Z s + h • v s) - k (Z r) (Z s)) / h) +
      ((k (Z r + h • v r) (Z s) - k (Z r) (Z s)) / h) * a s +
      (k (Z r + h • v r) (Z s + h • v s) - k (Z r + h • v r) (Z s) -
        k (Z r) (Z s + h • v s) + k (Z r) (Z s)) / h ^ 2)
  have hQ_nonneg : ∀ h : ℝ, h ≠ 0 → 0 ≤ Q h := fun h hh ↦ by
    let Z' : κ ⊕ κ → EuclideanSpace ℝ ι := Sum.elim Z fun r ↦ Z r + h • v r
    let w' : κ ⊕ κ → ℝ := Sum.elim (fun r ↦ a r - h⁻¹) fun _ ↦ h⁻¹
    have hpsd := (posSemidef_kernelGram hk Z').dotProduct_mulVec_nonneg w'
    have hcalc : star w' ⬝ᵥ (kernelGram k Z' Z' *ᵥ w') = Q h := by
      simp only [dotProduct, Matrix.mulVec, kernelGram_apply, Pi.star_apply, star_trivial,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, w', Z']
      have hsub_in : ∀ r s : κ,
          (a r - h⁻¹) * ((a s - h⁻¹) * k (Z r) (Z s)) +
            (a r - h⁻¹) * (h⁻¹ * k (Z r) (Z s + h • v s)) +
            (h⁻¹ * ((a s - h⁻¹) * k (Z r + h • v r) (Z s)) +
              h⁻¹ * (h⁻¹ * k (Z r + h • v r) (Z s + h • v s))) =
          a r * a s * k (Z r) (Z s) +
            a r * ((k (Z r) (Z s + h • v s) - k (Z r) (Z s)) / h) +
            ((k (Z r + h • v r) (Z s) - k (Z r) (Z s)) / h) * a s +
            (k (Z r + h • v r) (Z s + h • v s) - k (Z r + h • v r) (Z s) -
              k (Z r) (Z s + h • v s) + k (Z r) (Z s)) / h ^ 2 := fun r s ↦ by
        field_simp [hh]
        ring
      have hcomm1 : (∑ r : κ, (a r - h⁻¹) * (∑ s : κ, k (Z r) (Z s) * (a s - h⁻¹) +
          ∑ s : κ, k (Z r) (Z s + h • v s) * h⁻¹)) +
          ∑ r : κ, h⁻¹ * (∑ s : κ, k (Z r + h • v r) (Z s) * (a s - h⁻¹) +
            ∑ s : κ, k (Z r + h • v r) (Z s + h • v s) * h⁻¹) =
          ∑ r : κ, ∑ s : κ,
            ((a r - h⁻¹) * ((a s - h⁻¹) * k (Z r) (Z s)) +
              (a r - h⁻¹) * (h⁻¹ * k (Z r) (Z s + h • v s)) +
              (h⁻¹ * ((a s - h⁻¹) * k (Z r + h • v r) (Z s)) +
                h⁻¹ * (h⁻¹ * k (Z r + h • v r) (Z s + h • v s)))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      simpa [Q] using hcomm1.trans (Finset.sum_congr rfl fun r _ ↦
        Finset.sum_congr rfl fun s _ ↦ hsub_in r s)
    linarith [hcalc ▸ hpsd]
  have hQ_lim : Tendsto Q (𝓝[>] (0 : ℝ)) (𝓝 (star c ⬝ᵥ (derivKernelGram k Z Z *ᵥ c))) := by
    rw [quadForm_derivKernelGram_eq_fderiv hk_cd Z c]
    refine tendsto_finsetSum Finset.univ fun r _ ↦
      tendsto_finsetSum Finset.univ fun s _ ↦ ?_
    have ht1 : Tendsto (fun _ : ℝ ↦ a r * a s * F (Z r, Z s)) (𝓝[>] (0 : ℝ))
        (𝓝 (a r * a s * F (Z r, Z s))) := tendsto_const_nhds
    have ht2 : Tendsto (fun h : ℝ ↦ a r * ((k (Z r) (Z s + h • v s) - k (Z r) (Z s)) / h))
        (𝓝[>] (0 : ℝ)) (𝓝 (a r * fderiv ℝ F (Z r, Z s) (0, v s))) := by
      have hright : HasDerivAt (fun h : ℝ ↦ Z s + h • v s) (v s) (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v s)).const_add (Z s)
      have harg : HasDerivAt (fun h : ℝ ↦ (Z r, Z s + h • v s))
          ((0 : EuclideanSpace ℝ ι), v s) (0 : ℝ) :=
        (hasDerivAt_const (0 : ℝ) (Z r)).prodMk hright
      have hF_0 : HasFDerivAt F (fderiv ℝ F (Z r, Z s)) (Z r, Z s + (0 : ℝ) • v s) := by
        simpa [zero_smul, add_zero] using (hF_diff (Z r, Z s)).hasFDerivAt
      have hd : HasDerivAt (fun h : ℝ ↦ k (Z r) (Z s + h • v s))
          (fderiv ℝ F (Z r, Z s) (0, v s)) (0 : ℝ) := by
        convert hF_0.comp_hasDerivAt (0 : ℝ) harg using 1
        rfl
      have hs := hd.tendsto_slope_zero.mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx))
      have hs' : Tendsto (fun h : ℝ ↦ (k (Z r) (Z s + h • v s) - k (Z r) (Z s)) / h)
          (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ F (Z r, Z s) (0, v s))) := by
        simpa [slope, zero_smul, add_zero, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul] using hs
      exact tendsto_const_nhds.mul hs'
    have ht3 : Tendsto (fun h : ℝ ↦ ((k (Z r + h • v r) (Z s) - k (Z r) (Z s)) / h) * a s)
        (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ F (Z r, Z s) (v r, 0) * a s)) := by
      have hleft : HasDerivAt (fun h : ℝ ↦ Z r + h • v r) (v r) (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v r)).const_add (Z r)
      have harg : HasDerivAt (fun h : ℝ ↦ (Z r + h • v r, Z s))
          (v r, (0 : EuclideanSpace ℝ ι)) (0 : ℝ) :=
        hleft.prodMk (hasDerivAt_const (0 : ℝ) (Z s))
      have hF_0 : HasFDerivAt F (fderiv ℝ F (Z r, Z s)) (Z r + (0 : ℝ) • v r, Z s) := by
        simpa [zero_smul, add_zero] using (hF_diff (Z r, Z s)).hasFDerivAt
      have hd : HasDerivAt (fun h : ℝ ↦ k (Z r + h • v r) (Z s))
          (fderiv ℝ F (Z r, Z s) (v r, 0)) (0 : ℝ) := by
        convert hF_0.comp_hasDerivAt (0 : ℝ) harg using 1
        rfl
      have hs := hd.tendsto_slope_zero.mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx))
      have hs' : Tendsto (fun h : ℝ ↦ (k (Z r + h • v r) (Z s) - k (Z r) (Z s)) / h)
          (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ F (Z r, Z s) (v r, 0))) := by
        simpa [slope, zero_smul, add_zero, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul] using hs
      exact hs'.mul tendsto_const_nhds
    have ht4 := double_diff_quot_tendsto hk_cd (Z r) (Z s) (v r) (v s)
    exact ((ht1.add ht2).add ht3).add ht4
  refine ge_of_tendsto hQ_lim ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact hQ_nonneg h (ne_of_gt hh)

/-- **Block positive semidefiniteness of `derivGPCov`**: for a positive-semidefinite $C^2$ kernel
$k$ and $\lambda \neq 0$, the derivative-GP posterior covariance matrix
$\Sigma_{\mathrm{d}}(Z_\star, Z_\star)$ is symmetric positive semidefinite. -/
theorem posSemidef_derivGPCov {δ κ : Type*} [Fintype δ] [DecidableEq δ] [Finite κ]
    {k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}
    (hk : Matrix.PosSemidef k) (hk_cd : ContDiff ℝ 2 (Function.uncurry k))
    (Z : δ → EuclideanSpace ℝ ι) {lam : ℝ} (hlam : lam ≠ 0)
    (Z_star : κ → EuclideanSpace ℝ ι) :
    (derivGPCov k Z lam Z_star Z_star).PosSemidef := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  have hk_symm : ∀ a b, k a b = k b a := fun a b ↦ by simpa using hk.isHermitian.apply b a
  let φ : (κ × (Unit ⊕ ι)) ⊕ δ → (κ ⊕ δ) × (Unit ⊕ ι) :=
    Sum.elim (fun r ↦ (Sum.inl r.1, r.2)) (fun s ↦ (Sum.inr s, Sum.inl ()))
  let Kd_comb := (derivKernelGram k (Sum.elim Z_star Z) (Sum.elim Z_star Z)).submatrix φ φ
  have hKd_psd : Kd_comb.PosSemidef :=
    (posSemidef_derivKernelGram hk hk_cd (Sum.elim Z_star Z)).submatrix φ
  let N : Matrix ((κ × (Unit ⊕ ι)) ⊕ δ) ((κ × (Unit ⊕ ι)) ⊕ δ) ℝ :=
    Matrix.fromBlocks 0 0 0 (lam ^ 2 • (1 : Matrix δ δ ℝ))
  have hN_psd : N.PosSemidef := by
    let D_diag : Matrix ((κ × (Unit ⊕ ι)) ⊕ δ) ((κ × (Unit ⊕ ι)) ⊕ δ) ℝ :=
      Matrix.diagonal (Sum.elim (fun _ ↦ (0 : ℝ)) (fun _ ↦ lam ^ 2))
    have hD : D_diag.PosSemidef :=
      Matrix.PosSemidef.diagonal fun x ↦ by rcases x with _ | _ <;> simp [sq_nonneg]
    have hND : N = D_diag := by
      ext (r | s) (r' | s') <;> simp [N, D_diag, Matrix.diagonal_apply, Matrix.one_apply]
    exact hND ▸ hD
  let A := derivKernelGram k Z_star Z_star
  let B := derivKernelGram k Z_star Z * derivValueProj ι δ
  let Dmat := regKernelGram k Z lam
  have hB_conj : Bᴴ = (derivValueProj ι δ)ᵀ * derivKernelGram k Z Z_star := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      derivKernelGram_transpose hk_symm hk_cd Z_star Z]
  have hblocks_eq : Matrix.fromBlocks A B Bᴴ Dmat = Kd_comb + N := by
    ext (r | s) (r' | s')
    · simp [A, Kd_comb, N, φ]
    · dsimp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply, B, Kd_comb, N, φ]
      rw [mul_derivValueProj_apply]
      simp
    · rw [Matrix.fromBlocks_apply₂₁, hB_conj, transpose_derivValueProj_mul_apply]
      simp [Kd_comb, N, φ]
    · simp [Dmat, regKernelGram_apply, Kd_comb, N, φ, Matrix.one_apply]
  have hM_psd : (Matrix.fromBlocks A B Bᴴ Dmat).PosSemidef := hblocks_eq ▸ hKd_psd.add hN_psd
  have hschur := hM_psd.schur_complement₂₂_covariancePseudoInverse
  rw [Matrix.covariancePseudoInverse_of_posDef (posDef_regKernelGram hk Z hlam),
    hB_conj] at hschur
  simpa only [derivGPCov_def, A, B, Dmat] using hschur

end DerivativeConsistency

/-! ### Exact value-projection recovery, gradient consistency, and Gaussian sampling -/

section ValueRecoveryAndSampling

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Projecting the derivative Gram matrix onto value rows and columns recovers the scalar Gram
matrix: $P_\kappa^\top K_{\mathrm{d}}(Z_1, Z_2) P_\nu = K_{Z_1 Z_2}$. -/
theorem transpose_derivValueProj_mul_derivKernelGram_mul {κ ν : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (Z₁ : κ → EuclideanSpace ℝ ι) (Z₂ : ν → EuclideanSpace ℝ ι) :
    (derivValueProj ι κ)ᵀ * derivKernelGram k Z₁ Z₂ * derivValueProj ι ν =
      kernelGram k Z₁ Z₂ := by
  ext r s
  rw [Matrix.mul_assoc, transpose_derivValueProj_mul_apply, mul_derivValueProj_apply]
  rfl

/-- Value projection plus nugget equals the regularized scalar training Gram matrix:
$P_\delta^\top K_{\mathrm{d}}(Z, Z) P_\delta + \lambda^2 I_\delta = \tilde{K}_{ZZ}$. -/
theorem transpose_derivValueProj_mul_derivKernelGram_mul_add {δ : Type*}
    [Fintype δ] [DecidableEq δ]
    (k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (Z : δ → EuclideanSpace ℝ ι) (lam : ℝ) :
    (derivValueProj ι δ)ᵀ * derivKernelGram k Z Z * derivValueProj ι δ + lam ^ 2 • 1 =
      regKernelGram k Z lam := by
  rw [transpose_derivValueProj_mul_derivKernelGram_mul, regKernelGram_def, nuggetMatrix_def]

/-- Exact value-projection recovery of the scalar batch posterior mean:
$P_\kappa^\top \mu_{\mathrm{d}}(Z_\star) = \mu_{Z, \lambda, Y}(Z_\star)$. -/
theorem transpose_derivValueProj_mul_derivGPMean {δ κ : Type*} [Fintype δ] [DecidableEq δ]
    [Fintype κ] [DecidableEq κ]
    {k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ} (hk_symm : ∀ a b, k a b = k b a)
    (Z : δ → EuclideanSpace ℝ ι) (lam : ℝ) (Y : δ → ℝ) (Z_star : κ → EuclideanSpace ℝ ι) :
    (derivValueProj ι κ)ᵀ *ᵥ derivGPMean k Z lam Y Z_star = gpRegBatchMean k Z lam Y Z_star := by
  rw [derivGPMean_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    transpose_derivValueProj_mul_derivKernelGram_mul, gpRegBatchMean_eq_mulVec hk_symm]

/-- Exact value-projection recovery of the scalar batch posterior covariance:
$P_\kappa^\top \Sigma_{\mathrm{d}}(Z_1, Z_2) P_\nu = \Sigma_{Z, \lambda}(Z_1, Z_2)$. -/
theorem transpose_derivValueProj_mul_derivGPCov_mul {δ κ ν : Type*}
    [Fintype δ] [DecidableEq δ] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ} (hk_symm : ∀ a b, k a b = k b a)
    (Z : δ → EuclideanSpace ℝ ι) (lam : ℝ)
    (Z₁ : κ → EuclideanSpace ℝ ι) (Z₂ : ν → EuclideanSpace ℝ ι) :
    (derivValueProj ι κ)ᵀ * derivGPCov k Z lam Z₁ Z₂ * derivValueProj ι ν =
      gpRegBatchCov k Z lam Z₁ Z₂ := by
  rw [derivGPCov_def, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.mul_assoc (derivValueProj ι κ)ᵀ,
    transpose_derivValueProj_mul_derivKernelGram_mul, gpRegBatchCov_eq_sub hk_symm]
  congr 1
  calc _
      = ((derivValueProj ι κ)ᵀ * derivKernelGram k Z₁ Z * derivValueProj ι δ) *
          (regKernelGram k Z lam)⁻¹ *
          ((derivValueProj ι δ)ᵀ * derivKernelGram k Z Z₂ * derivValueProj ι ν) := by
        simp only [Matrix.mul_assoc]
    _ = kernelGram k Z₁ Z * (regKernelGram k Z lam)⁻¹ * kernelGram k Z Z₂ := by
        rw [transpose_derivValueProj_mul_derivKernelGram_mul,
          transpose_derivValueProj_mul_derivKernelGram_mul]

/-- **Mean-gradient consistency**: every derivative component $\mu_{\mathrm{d}}(z_\star)_{(0, j)}$
equals the exact partial derivative $\partial_j \mu_{Z, \lambda, Y}(z_\star)$ of the scalar GP
posterior mean. -/
theorem fderiv_gpRegMean_apply_single {δ : Type*} [Fintype δ] [DecidableEq δ]
    {k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ} (hk_symm : ∀ a b, k a b = k b a)
    (hk_diff : ∀ z', Differentiable ℝ (fun z ↦ k z z'))
    (Z : δ → EuclideanSpace ℝ ι) (lam : ℝ) (Y : δ → ℝ)
    (z_star : EuclideanSpace ℝ ι) (j : ι) :
    fderiv ℝ (gpRegMean k Z lam Y) z_star (EuclideanSpace.single j 1) =
      derivGPMean k Z lam Y (fun _ : Fin 1 ↦ z_star) (0, Sum.inr j) := by
  let c : δ → ℝ := (regKernelGram k Z lam)⁻¹ *ᵥ Y
  have hmean : gpRegMean k Z lam Y = fun z ↦ ∑ m : δ, c m * k z (Z m) := by
    ext z
    rw [gpRegMean_def, dotProduct]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [kernelVec_apply, hk_symm (Z m) z, mul_comm]
  have hterm_diff : ∀ m ∈ (Finset.univ : Finset δ),
      HasFDerivAt (fun z ↦ c m * k z (Z m))
        (c m • fderiv ℝ (fun z ↦ k z (Z m)) z_star) z_star := fun m _ ↦
    ((hk_diff (Z m) z_star).hasFDerivAt).const_smul (c m)
  have hsum_has := HasFDerivAt.sum hterm_diff
  have hsum_fn : (∑ m ∈ (Finset.univ : Finset δ), fun z ↦ c m * k z (Z m)) =
      gpRegMean k Z lam Y := by
    ext z; simp [hmean]
  rw [hsum_fn] at hsum_has
  rw [hsum_has.fderiv, derivGPMean_def, Matrix.mulVec, dotProduct]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_derivValueProj_apply, derivKernelGram_apply, derivKernelBlock_inr_inl]
  dsimp only [c]
  ring

/-- **Gaussian square-root sampling law**: the affine map $x \mapsto \mu_{\mathrm{d}}(Z_\star) +
\Sigma_{\mathrm{d}}(Z_\star, Z_\star)^{1/2} x$ pushes `stdGaussian` forward to the multivariate
Gaussian $\mathcal{N}(\mu_{\mathrm{d}}(Z_\star), \Sigma_{\mathrm{d}}(Z_\star, Z_\star))$. -/
theorem hasLaw_derivGPSqrtSample {δ κ : Type*} [Fintype δ] [DecidableEq δ]
    [Fintype κ] [DecidableEq κ]
    {k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}
    (hk : Matrix.PosSemidef k) (hk_cd : ContDiff ℝ 2 (Function.uncurry k))
    (Z : δ → EuclideanSpace ℝ ι) {lam : ℝ} (hlam : lam ≠ 0)
    (Y : δ → ℝ) (Z_star : κ → EuclideanSpace ℝ ι)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → EuclideanSpace ℝ (κ × (Unit ⊕ ι))}
    (hη : HasLaw η (stdGaussian (EuclideanSpace ℝ (κ × (Unit ⊕ ι)))) P) :
    let μ := WithLp.toLp 2 (derivGPMean k Z lam Y Z_star)
    let S := derivGPCov k Z lam Z_star Z_star
    HasLaw (fun ω ↦ μ + (CFC.sqrt S).toEuclideanLin (η ω))
      (multivariateGaussian μ S) P := by
  intro μ S
  have hS_psd := posSemidef_derivGPCov hk hk_cd Z hlam Z_star
  refine ⟨by fun_prop, ?_⟩
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (κ × (Unit ⊕ ι))) Matrix.PosSemidef.one (CFC.sqrt S) μ
  have hsqrt_symm : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian.eq]
  have hcov : CFC.sqrt S * 1 * (CFC.sqrt S)ᵀ = S := by
    rw [Matrix.mul_one, hsqrt_symm, CFC.sqrt_mul_sqrt_self _ hS_psd.nonneg]
  rw [map_zero, zero_add, hcov, multivariateGaussian_zero_one] at haff
  have hfun : (fun ω ↦ μ + (CFC.sqrt S).toEuclideanLin (η ω)) =
      (fun x ↦ (CFC.sqrt S).toEuclideanLin x + μ) ∘ η := by
    ext ω i; simp [add_comm]
  rw [hfun, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hη.aemeasurable, hη.map_eq]
  exact haff

/-- **Projected value marginal law**: projecting a derivative-GP sample onto its value components
via $P_\kappa^\top$ recovers the scalar GP posterior law
$\mathcal{N}(\mu_{Z, \lambda, Y}(Z_\star), \Sigma_{Z, \lambda}(Z_\star, Z_\star))$. -/
theorem hasLaw_valueProj_derivGPSqrtSample {δ κ : Type*} [Fintype δ] [DecidableEq δ]
    [Fintype κ] [DecidableEq κ]
    {k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}
    (hk : Matrix.PosSemidef k) (hk_cd : ContDiff ℝ 2 (Function.uncurry k))
    (Z : δ → EuclideanSpace ℝ ι) {lam : ℝ} (hlam : lam ≠ 0)
    (Y : δ → ℝ) (Z_star : κ → EuclideanSpace ℝ ι)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → EuclideanSpace ℝ (κ × (Unit ⊕ ι))}
    (hη : HasLaw η (stdGaussian (EuclideanSpace ℝ (κ × (Unit ⊕ ι)))) P) :
    let μ := WithLp.toLp 2 (derivGPMean k Z lam Y Z_star)
    let S := derivGPCov k Z lam Z_star Z_star
    HasLaw (fun ω ↦ ((derivValueProj ι κ)ᵀ).toEuclideanLin (μ + (CFC.sqrt S).toEuclideanLin (η ω)))
      (multivariateGaussian (WithLp.toLp 2 (gpRegBatchMean k Z lam Y Z_star))
        (gpRegBatchCov k Z lam Z_star Z_star)) P := by
  intro μ S
  have hk_symm : ∀ a b, k a b = k b a := fun a b ↦ by simpa using hk.isHermitian.apply b a
  have hG := hasLaw_derivGPSqrtSample hk hk_cd Z hlam Y Z_star hη
  dsimp only at hG
  have hS_psd := posSemidef_derivGPCov hk hk_cd Z hlam Z_star
  have haff := TauCeti.Probability.map_affine_multivariateGaussian μ hS_psd
    (derivValueProj ι κ)ᵀ 0
  have hmean : ((derivValueProj ι κ)ᵀ).toEuclideanLin μ =
      WithLp.toLp 2 (gpRegBatchMean k Z lam Y Z_star) := by
    ext r
    have heq := congrFun (transpose_derivValueProj_mul_derivGPMean hk_symm Z lam Y Z_star) r
    simpa [μ, Matrix.toLpLin_apply] using heq
  have hcov : (derivValueProj ι κ)ᵀ * S * ((derivValueProj ι κ)ᵀ)ᵀ =
      gpRegBatchCov k Z lam Z_star Z_star := by
    rw [Matrix.transpose_transpose]
    exact transpose_derivValueProj_mul_derivGPCov_mul hk_symm Z lam Z_star Z_star
  rw [hmean, hcov, add_zero] at haff
  have hproj : HasLaw ((derivValueProj ι κ)ᵀ.toEuclideanLin)
      (multivariateGaussian (WithLp.toLp 2 (gpRegBatchMean k Z lam Y Z_star))
        (gpRegBatchCov k Z lam Z_star Z_star))
      (multivariateGaussian μ S) := by
    refine ⟨by fun_prop, ?_⟩
    simpa using haff
  exact hproj.comp hG

end ValueRecoveryAndSampling

/-! ### Swapped-derivative counterexamples and non-vacuity witness -/

section SwappedCounterexamples

/-- Strict positive definiteness of `rbfKernel c` on `EuclideanSpace ℝ (Fin 1)` for `c > 0`. -/
theorem isStrictlyPosDef_rbfKernel_finOne {c : ℝ} (hc : 0 < c) :
    Matrix.IsStrictlyPosDef (rbfKernel (V := EuclideanSpace ℝ (Fin 1)) c) := by
  let μ := gaussianReal (0 : ℝ) 1
  have hopen : μ.IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  have hchar : TauCeti.IsStrictlyPositiveDefiniteSub (MeasureTheory.charFun μ) :=
    TauCeti.isStrictlyPositiveDefiniteSub_charFun μ
  have hreal : Matrix.IsStrictlyPosDef fun a b : ℝ ↦ Real.exp (-(a - b) ^ 2 / 2) := by
    have hre := Matrix.IsStrictlyPosDef.re (TauCeti.isStrictlyPositiveDefiniteSub_iff.mp hchar)
    have heq : (fun a b : ℝ ↦ RCLike.re (MeasureTheory.charFun μ (a - b))) =
        fun a b : ℝ ↦ Real.exp (-(a - b) ^ 2 / 2) := by
      ext a b
      rw [charFun_gaussianReal, RCLike.re_to_complex]
      have harg : (↑(a - b) * ↑(0 : ℝ) * Complex.I - ↑(1 : NNReal) * ↑(a - b) ^ 2 / 2 : ℂ) =
          ↑(-((a - b) ^ 2 / 2 : ℝ)) := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_re, neg_div]
    exact heq ▸ hre
  let s : ℝ := Real.sqrt (2 * c)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ s * z.ofLp 0
  have hφ_inj : Function.Injective φ := fun z₁ z₂ h ↦ by
    ext i; fin_cases i
    exact mul_left_cancel₀ hs_ne h
  have hpull := hreal.comp_injective hφ_inj
  have heq : (fun x y : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(φ x - φ y) ^ 2 / 2)) =
      rbfKernel (V := EuclideanSpace ℝ (Fin 1)) c := by
    ext x y
    rw [rbfKernel_def, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, φ]
    congr 1
    have hs2 : s ^ 2 = 2 * c := Real.sq_sqrt (by positivity)
    nlinarith [hs2]
  exact heq ▸ hpull

/-- **Failure of positive semidefiniteness under swapped off-diagonal derivatives**: there exists
a $C^\infty$ strictly positive-definite kernel on `EuclideanSpace ℝ (Fin 1)` and a two-point batch
$Z = (0, \frac{\pi}{20} e_1)$ whose swapped derivative Gram matrix fails to be positive
semidefinite. -/
theorem exists_not_posSemidef_derivKernelGramSwap :
    ∃ (k : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (Z : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ ⊤ (Function.uncurry k) ∧
      Matrix.IsStrictlyPosDef k ∧
      ¬ (derivKernelGramSwap k Z Z).PosSemidef := by
  let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ 2 + Real.sin (10 * z.ofLp 0)
  let k : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun zₐ z_b ↦ ψ zₐ * ψ z_b * rbfKernel (1 / 2) zₐ z_b
  let Z : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, WithLp.toLp 2 ![Real.pi / 20]]
  have hψ_cd : ContDiff ℝ ⊤ ψ := by
    have hlin : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 1) ↦ 10 * z.ofLp 0) :=
      contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff)
    exact contDiff_const.add (Real.contDiff_sin.comp hlin)
  have hk_cd : ContDiff ℝ ⊤ (Function.uncurry k) := by
    have hk_eq : Function.uncurry k =
        fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          ψ p.1 * ψ p.2 * rbfKernel (1 / 2) p.1 p.2 := rfl
    rw [hk_eq]
    exact ((hψ_cd.comp contDiff_fst).mul (hψ_cd.comp contDiff_snd)).mul
      (contDiff_rbfKernel (V := EuclideanSpace ℝ (Fin 1)) (1 / 2))
  have hk_spd : Matrix.IsStrictlyPosDef k := by
    have hrbf := isStrictlyPosDef_rbfKernel_finOne (c := 1 / 2) (by norm_num)
    have hrank : Matrix.PosSemidef (fun zₐ z_b : EuclideanSpace ℝ (Fin 1) ↦ ψ zₐ * ψ z_b) := by
      simpa using TauCeti.posSemidef_rankOne ψ
    have hdiag : ∀ z : EuclideanSpace ℝ (Fin 1), 0 < RCLike.re (ψ z * ψ z) := fun z ↦ by
      have hψ1 : 1 ≤ ψ z := by
        dsimp only [ψ]
        linarith [Real.neg_one_le_sin (10 * z.ofLp 0)]
      dsimp only [RCLike.re_to_real]
      nlinarith
    have hmul := hrbf.hadamard_posSemidef hrank hdiag
    have heq : (fun x y ↦ rbfKernel (1 / 2) x y * (ψ x * ψ y)) = k := by
      ext x y; dsimp only [k]; ring
    exact heq ▸ hmul
  refine ⟨k, Z, hk_cd, hk_spd, fun hpsd ↦ ?_⟩
  let v : Fin 2 × (Unit ⊕ Fin 1) → ℝ := fun p ↦
    if p = (0, Sum.inl ()) then 8 else if p = (1, Sum.inr 0) then -1 else 0
  have hnonneg := hpsd.dotProduct_mulVec_nonneg v
  let z₁ : EuclideanSpace ℝ (Fin 1) := Z 0
  let z₂ : EuclideanSpace ℝ (Fin 1) := Z 1
  have hz₁ : z₁ = 0 := rfl
  have hz₂₀ : z₂.ofLp 0 = Real.pi / 20 := by simp [z₂, Z]
  have hψ₁ : ψ z₁ = 2 := by simp [ψ, hz₁]
  have hψ₂ : ψ z₂ = 3 := by
    simp only [ψ, hz₂₀, show 10 * (Real.pi / 20) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  have hk11 : k z₁ z₁ = 4 := by
    dsimp only [k]
    rw [hψ₁, hz₁]
    simp; norm_num
  have hψ_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 2 + Real.sin (10 * s))
      (10 * Real.cos (10 * t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 10 * s) 10 t := by simpa using (hasDerivAt_id t).const_mul 10
    simpa [mul_comm] using (h1.sin).const_add 2
  have hexp_deriv : ∀ a t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-(s - a) ^ 2 / 2))
      (-(t - a) * Real.exp (-(t - a) ^ 2 / 2)) t := fun a t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(s - a) ^ 2 / 2) (-(t - a)) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ (s - a) ^ 2) (2 * (t - a)) t := by
        simpa using ((hasDerivAt_id t).sub_const a).fun_pow 2
      convert hp.neg.div_const 2 using 1
      ring
    simpa [mul_comm] using h1.exp
  have hrbf_coord : ∀ x y : EuclideanSpace ℝ (Fin 1),
      rbfKernel (1 / 2) x y = Real.exp (-(x.ofLp 0 - y.ofLp 0) ^ 2 / 2) := fun x y ↦ by
    rw [rbfKernel_def, EuclideanSpace.norm_sq_eq]
    simp
    ring_nf
  have hk_symm : ∀ a b, k a b = k b a := fun a b ↦ by
    dsimp only [k]; rw [rbfKernel_symm]; ring
  have hk_diff_left : ∀ y' z : EuclideanSpace ℝ (Fin 1), DifferentiableAt ℝ (fun x ↦ k x y') z :=
    fun y' z ↦ by
      change DifferentiableAt ℝ (Function.uncurry k ∘ fun e ↦ (e, y')) z
      exact (hk_cd.differentiable (by decide) (z, y')).comp z
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) z y').differentiableAt
  have he₁_arg : ∀ z : EuclideanSpace ℝ (Fin 1),
      HasDerivAt (fun t : ℝ ↦ z + t • EuclideanSpace.single (0 : Fin 1) 1)
        (EuclideanSpace.single (0 : Fin 1) 1) 0 := fun z ↦ by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single (0 : Fin 1) 1)).const_add z
  have hd1_12 : derivKernelBlockSwap k z₁ z₂ (Sum.inl ()) (Sum.inr 0) > 29 := by
    rw [derivKernelBlockSwap_inl_inr]
    have hcomp : HasDerivAt (fun t : ℝ ↦ k (z₁ + t • EuclideanSpace.single 0 1) z₂)
        (fderiv ℝ (fun x ↦ k x z₂) z₁ (EuclideanSpace.single 0 1)) 0 := by
      have hd := (hk_diff_left z₂ z₁).hasFDerivAt
      rw [show z₁ = z₁ + (0 : ℝ) • EuclideanSpace.single (0 : Fin 1) 1 by simp] at hd
      convert hd.comp_hasDerivAt (0 : ℝ) (he₁_arg z₁) using 1
      · rfl
      · simp
    have hcalc := ((hψ_deriv 0).mul_const 3).mul (hexp_deriv (z₂.ofLp 0) 0)
    have hfun : (fun t : ℝ ↦ k (z₁ + t • EuclideanSpace.single 0 1) z₂) =
        fun t : ℝ ↦ (2 + Real.sin (10 * t)) * 3 * Real.exp (-(t - z₂.ofLp 0) ^ 2 / 2) := by
      ext t
      have hcoord : (z₁ + t • EuclideanSpace.single (0 : Fin 1) 1).ofLp 0 = t := by simp [hz₁]
      simp only [k, ψ, hrbf_coord, hcoord]
      rw [show (2 + Real.sin (10 * z₂.ofLp 0)) = 3 by simpa [ψ] using hψ₂]
    rw [hfun] at hcomp
    have hval := hcomp.unique hcalc
    rw [hval]
    have hexp_ge : 0.98 < Real.exp (-(0 - z₂.ofLp 0) ^ 2 / 2) := by
      have hz2_lt : z₂.ofLp 0 < 0.2 := by rw [hz₂₀]; linarith [Real.pi_lt_four]
      have hz2_gt : 0 < z₂.ofLp 0 := by rw [hz₂₀]; positivity
      have harg : -0.02 < -(0 - z₂.ofLp 0) ^ 2 / 2 := by nlinarith
      linarith [Real.add_one_lt_exp (by norm_num : (-0.02 : ℝ) ≠ 0),
        Real.exp_lt_exp.mpr harg]
    have hz2_pos : 0 < z₂.ofLp 0 := by rw [hz₂₀]; positivity
    simp only [Real.cos_zero, mul_one, Real.sin_zero, add_zero, mul_zero]
    nlinarith [Real.exp_pos (-(0 - z₂.ofLp 0) ^ 2 / 2)]
  have hd2_21 : derivKernelBlockSwap k z₂ z₁ (Sum.inr 0) (Sum.inl ()) =
      derivKernelBlockSwap k z₁ z₂ (Sum.inl ()) (Sum.inr 0) := by
    simp only [derivKernelBlockSwap_inr_inl, derivKernelBlockSwap_inl_inr]
    rw [show (fun z ↦ k z₂ z) = fun z ↦ k z z₂ from funext (hk_symm z₂)]
  have hd12_22 : derivKernelBlockSwap k z₂ z₂ (Sum.inr 0) (Sum.inr 0) = 9 := by
    rw [derivKernelBlockSwap_inr_inr]
    have hstep1 : ∀ zₐ : EuclideanSpace ℝ (Fin 1),
        fderiv ℝ (fun z_b ↦ k zₐ z_b) z₂ (EuclideanSpace.single 0 1) =
        ψ zₐ * 3 * (zₐ.ofLp 0 - z₂.ofLp 0) * Real.exp (-(zₐ.ofLp 0 - z₂.ofLp 0) ^ 2 / 2) :=
      fun zₐ ↦ by
      have hk_diff_r : DifferentiableAt ℝ (fun z_b ↦ k zₐ z_b) z₂ := by
        change DifferentiableAt ℝ (Function.uncurry k ∘ fun e ↦ (zₐ, e)) z₂
        exact (hk_cd.differentiable (by decide) (zₐ, z₂)).comp z₂
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) zₐ z₂).differentiableAt
      have hcomp : HasDerivAt (fun t : ℝ ↦ k zₐ (z₂ + t • EuclideanSpace.single 0 1))
          (fderiv ℝ (fun z_b ↦ k zₐ z_b) z₂ (EuclideanSpace.single 0 1)) 0 := by
        have hd := hk_diff_r.hasFDerivAt
        rw [show z₂ = z₂ + (0 : ℝ) • EuclideanSpace.single (0 : Fin 1) 1 by simp] at hd
        convert hd.comp_hasDerivAt (0 : ℝ) (he₁_arg z₂) using 1
        · rfl
        · simp
      have hfun : (fun t : ℝ ↦ k zₐ (z₂ + t • EuclideanSpace.single 0 1)) =
          fun t : ℝ ↦ ψ zₐ * (2 + Real.sin (10 * (z₂.ofLp 0 + t))) *
            Real.exp (-(zₐ.ofLp 0 - (z₂.ofLp 0 + t)) ^ 2 / 2) := by
        ext t
        have hc : (z₂ + t • EuclideanSpace.single (0 : Fin 1) 1).ofLp 0 = z₂.ofLp 0 + t := by simp
        simp only [k, ψ, hrbf_coord, hc]
      rw [hfun] at hcomp
      have hsin : HasDerivAt (fun t : ℝ ↦ 2 + Real.sin (10 * (z₂.ofLp 0 + t))) 0 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 10 * (z₂.ofLp 0 + t)) 10 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add (z₂.ofLp 0)).const_mul 10
        have hcos : Real.cos (10 * z₂.ofLp 0) = 0 := by
          simp [hz₂₀, show 10 * (Real.pi / 20) = Real.pi / 2 by ring]
        simpa [hcos] using (h1.sin).const_add 2
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(zₐ.ofLp 0 - (z₂.ofLp 0 + t)) ^ 2 / 2))
          ((zₐ.ofLp 0 - z₂.ofLp 0) * Real.exp (-(zₐ.ofLp 0 - z₂.ofLp 0) ^ 2 / 2)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ -(zₐ.ofLp 0 - (z₂.ofLp 0 + t)) ^ 2 / 2)
            (zₐ.ofLp 0 - z₂.ofLp 0) 0 := by
          have hs : HasDerivAt (fun t : ℝ ↦ zₐ.ofLp 0 - (z₂.ofLp 0 + t)) (-1) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).const_add (z₂.ofLp 0)).const_sub (zₐ.ofLp 0)
          have hp : HasDerivAt (fun t : ℝ ↦ (zₐ.ofLp 0 - (z₂.ofLp 0 + t)) ^ 2)
              (2 * (zₐ.ofLp 0 - z₂.ofLp 0) * (-1)) 0 := by
            simpa using hs.fun_pow 2
          convert hp.neg.div_const 2 using 1
          ring
        simpa [mul_comm] using h1.exp
      have hcalc := (hsin.const_mul (ψ zₐ)).mul hexp
      have hsin0 : 2 + Real.sin (10 * (z₂.ofLp 0 + 0)) = 3 := by simpa [ψ] using hψ₂
      have hu := hcomp.unique hcalc
      simp only [hsin0, mul_zero, zero_mul, zero_add] at hu
      rw [hu]; ring
    simp_rw [hstep1]
    have hdiff2 : DifferentiableAt ℝ (fun zₐ ↦
        ψ zₐ * 3 * (zₐ.ofLp 0 - z₂.ofLp 0) *
          Real.exp (-(zₐ.ofLp 0 - z₂.ofLp 0) ^ 2 / 2)) z₂ := by
      have hder : (fun zₐ : EuclideanSpace ℝ (Fin 1) ↦
          fderiv ℝ (fun z_b ↦ k zₐ z_b) z₂ (EuclideanSpace.single 0 1)) =
          fun zₐ ↦ ψ zₐ * 3 * (zₐ.ofLp 0 - z₂.ofLp 0) *
            Real.exp (-(zₐ.ofLp 0 - z₂.ofLp 0) ^ 2 / 2) := by
        ext zₐ; exact hstep1 zₐ
      rw [← hder]
      let L : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single 0 1)
      have hF_diff : Differentiable ℝ (Function.uncurry k) := hk_cd.differentiable (by decide)
      have hDF_diff : Differentiable ℝ (fderiv ℝ (Function.uncurry k)) :=
        (hk_cd.fderiv_right (m := 1) (by norm_num)).differentiable (by decide)
      have hfun : (fun zₐ ↦ fderiv ℝ (fun z_b ↦ k zₐ z_b) z₂ (EuclideanSpace.single 0 1)) =
          fun zₐ ↦ L (fderiv ℝ (Function.uncurry k) (zₐ, z₂)) := by
        ext zₐ; exact fderiv_slice_right_eq hF_diff zₐ z₂ (EuclideanSpace.single 0 1)
      rw [hfun]
      exact (L.differentiable.comp
        (hDF_diff.comp (differentiable_id.prodMk (differentiable_const z₂)))) z₂
    have hcomp2 : HasDerivAt (fun t : ℝ ↦
        ψ (z₂ + t • EuclideanSpace.single 0 1) * 3 *
          ((z₂ + t • EuclideanSpace.single 0 1).ofLp 0 - z₂.ofLp 0) *
          Real.exp (-((z₂ + t • EuclideanSpace.single 0 1).ofLp 0 - z₂.ofLp 0) ^ 2 / 2))
        (fderiv ℝ (fun zₐ ↦ ψ zₐ * 3 * (zₐ.ofLp 0 - z₂.ofLp 0) *
          Real.exp (-(zₐ.ofLp 0 - z₂.ofLp 0) ^ 2 / 2)) z₂ (EuclideanSpace.single 0 1)) 0 := by
      have hd : HasFDerivAt (fun zₐ ↦ ψ zₐ * 3 * (zₐ.ofLp 0 - z₂.ofLp 0) *
          Real.exp (-(zₐ.ofLp 0 - z₂.ofLp 0) ^ 2 / 2))
          (fderiv ℝ (fun zₐ ↦ ψ zₐ * 3 * (zₐ.ofLp 0 - z₂.ofLp 0) *
            Real.exp (-(zₐ.ofLp 0 - z₂.ofLp 0) ^ 2 / 2)) z₂)
          (z₂ + (0 : ℝ) • EuclideanSpace.single (0 : Fin 1) 1) := by
        rw [zero_smul, add_zero]
        exact hdiff2.hasFDerivAt
      convert hd.comp_hasDerivAt (0 : ℝ) (he₁_arg z₂) using 1
      rfl
    have hfun2 : (fun t : ℝ ↦
        ψ (z₂ + t • EuclideanSpace.single 0 1) * 3 *
          ((z₂ + t • EuclideanSpace.single 0 1).ofLp 0 - z₂.ofLp 0) *
          Real.exp (-((z₂ + t • EuclideanSpace.single 0 1).ofLp 0 - z₂.ofLp 0) ^ 2 / 2)) =
        fun t : ℝ ↦ (2 + Real.sin (10 * (z₂.ofLp 0 + t))) * 3 * t *
          Real.exp (-t ^ 2 / 2) := by
      ext t
      have hc : (z₂ + t • EuclideanSpace.single (0 : Fin 1) 1).ofLp 0 = z₂.ofLp 0 + t := by simp
      simp [ψ, hc]
    rw [hfun2] at hcomp2
    have hlin_t : HasDerivAt (fun t : ℝ ↦ (2 + Real.sin (10 * (z₂.ofLp 0 + t))) * 3 * t)
        ((2 + Real.sin (10 * z₂.ofLp 0)) * 3 * 1) 0 := by
      have hbase : HasDerivAt (fun t : ℝ ↦ (2 + Real.sin (10 * (z₂.ofLp 0 + t))) * 3)
          0 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 10 * (z₂.ofLp 0 + t)) 10 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add (z₂.ofLp 0)).const_mul 10
        have hcos : Real.cos (10 * z₂.ofLp 0) = 0 := by
          simp [hz₂₀, show 10 * (Real.pi / 20) = Real.pi / 2 by ring]
        simpa [hcos] using ((h1.sin).const_add 2).mul_const 3
      convert hbase.mul (hasDerivAt_id (0 : ℝ)) using 1
      · rfl
      · simp
    have hexp0 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) 0 0 := by
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).fun_pow 2
      have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) 0 0 := by
        simpa using hpow.neg.div_const 2
      simpa using h1.exp
    have hcalc2 := hlin_t.mul hexp0
    have hsin0 : 2 + Real.sin (10 * z₂.ofLp 0) = 3 := by simpa [ψ] using hψ₂
    have hu := hcomp2.unique hcalc2
    simp only [hsin0, mul_one, mul_zero, add_zero] at hu
    norm_num at hu
    linarith
  have hsum_v : star v ⬝ᵥ (derivKernelGramSwap k Z Z *ᵥ v) =
      64 * derivKernelBlockSwap k z₁ z₁ (Sum.inl ()) (Sum.inl ()) -
        8 * derivKernelBlockSwap k z₁ z₂ (Sum.inl ()) (Sum.inr 0) -
        8 * derivKernelBlockSwap k z₂ z₁ (Sum.inr 0) (Sum.inl ()) +
        derivKernelBlockSwap k z₂ z₂ (Sum.inr 0) (Sum.inr 0) := by
    have hsplit : ∀ (f : (Fin 2 × (Unit ⊕ Fin 1)) → ℝ),
        ∑ p : Fin 2 × (Unit ⊕ Fin 1), f p =
          f (0, Sum.inl ()) + f (0, Sum.inr 0) + f (1, Sum.inl ()) + f (1, Sum.inr 0) :=
      fun f ↦ by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_sum_type, Fin.sum_univ_one]
      simp [PUnit.default_eq_unit]
      ring
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, derivKernelGramSwap_apply]
    rw [hsplit]
    have hrow : ∀ p : Fin 2 × (Unit ⊕ Fin 1),
        (∑ y : Fin 2 × (Unit ⊕ Fin 1),
          derivKernelBlockSwap k (Z p.1) (Z y.1) p.2 y.2 * v y) =
          8 * derivKernelBlockSwap k (Z p.1) z₁ p.2 (Sum.inl ()) -
            derivKernelBlockSwap k (Z p.1) z₂ p.2 (Sum.inr 0) := fun p ↦ by
      rw [hsplit]
      simp [v, z₁, z₂]
      ring
    rw [hrow (0, Sum.inl ()), hrow (0, Sum.inr 0), hrow (1, Sum.inl ()), hrow (1, Sum.inr 0)]
    simp [v, z₁, z₂]
    ring
  rw [hsum_v, derivKernelBlockSwap_inl_inl, hk11, hd2_21, hd12_22] at hnonneg
  linarith

/-- **Sign inversion of posterior mean gradients under swapped derivative kernels**: for
`rbfKernel (1 / 2)` on `EuclideanSpace ℝ ι` ($d \ge 1$) with $D = 1$, $Z_1 = 0$, $\lambda > 0$,
$Y_1 = 1$, and $z_\star = e_j$, the swapped derivative coordinate equals the exact negative of the
true partial derivative of `gpRegMean` (and hence disagrees strictly). -/
theorem derivGPMeanSwap_eq_neg_fderiv_rbfKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {j : ι} {lam : ℝ} (hlam : 0 < lam) :
    let k := rbfKernel (V := EuclideanSpace ℝ ι) (1 / 2)
    let Z : Fin 1 → EuclideanSpace ℝ ι := fun _ ↦ 0
    let Y : Fin 1 → ℝ := fun _ ↦ 1
    let z_star : EuclideanSpace ℝ ι := EuclideanSpace.single j (1 : ℝ)
    derivGPMeanSwap k Z lam Y (fun _ : Fin 1 ↦ z_star) (0, Sum.inr j) =
      -fderiv ℝ (gpRegMean k Z lam Y) z_star (EuclideanSpace.single j 1) ∧
    derivGPMeanSwap k Z lam Y (fun _ : Fin 1 ↦ z_star) (0, Sum.inr j) ≠
      fderiv ℝ (gpRegMean k Z lam Y) z_star (EuclideanSpace.single j 1) := by
  intro k Z Y z_star
  have hreg_inv : (regKernelGram k Z lam)⁻¹ =
      (1 + lam ^ 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hreg : regKernelGram k Z lam = (1 + lam ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext a b; fin_cases a; fin_cases b; simp [regKernelGram_apply, k, Z]
    rw [hreg]
    exact Matrix.inv_eq_right_inv (by
      ext a b; fin_cases a; fin_cases b
      simp; field_simp [show 1 + lam ^ 2 ≠ 0 by positivity])
  have hcd : ContDiff ℝ 2 (Function.uncurry k) :=
    (contDiff_rbfKernel (V := EuclideanSpace ℝ ι) (1 / 2)).of_le (by simp)
  have hk_diff : ∀ z', Differentiable ℝ (fun z ↦ k z z') := fun z' z ↦ by
    change DifferentiableAt ℝ (Function.uncurry k ∘ fun e ↦ (e, z')) z
    exact (hcd.differentiable (by decide) (z, z')).comp z
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) z z').differentiableAt
  have hnorm_sq : ∀ x : EuclideanSpace ℝ ι,
      HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := fun x ↦ by
    rw [show ((2 : ℝ) • innerSL ℝ x) = ((2 : ℕ) • innerSL ℝ x) by simp [two_smul]]
    exact (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hdf_z : fderiv ℝ (fun z ↦ k z 0) z_star (EuclideanSpace.single j 1) =
      -Real.exp (-(1 / 2 : ℝ)) := by
    have hhas : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2))
        (Real.exp (-(1 / 2 : ℝ) * ‖z_star‖ ^ 2) •
          ((-(1 / 2 : ℝ)) • ((2 : ℝ) • innerSL ℝ z_star))) z_star := by
      have harg := (hnorm_sq z_star).const_mul (-(1 / 2 : ℝ))
      simpa using harg.exp
    have heq : (fun z : EuclideanSpace ℝ ι ↦ k z 0) =
        fun z ↦ Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) := by
      ext z; simp [k, rbfKernel_def]
    rw [heq, hhas.fderiv]
    have hnorm1 : ‖z_star‖ ^ 2 = 1 := by
      simp [z_star, PiLp.norm_single]
    have hin1 : ⟪z_star, EuclideanSpace.single j (1 : ℝ)⟫ = 1 := by
      simp [z_star]
    simp [hnorm1, hin1]
  have hdf_0 : fderiv ℝ (fun z ↦ k z_star z) 0 (EuclideanSpace.single j 1) =
      Real.exp (-(1 / 2 : ℝ)) := by
    have heq : (fun z : EuclideanSpace ℝ ι ↦ k z_star z) =
        fun z ↦ k (z_star - z) 0 := by
      ext z; simp [k, rbfKernel_def]
    have hhas : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ k (z_star - z) 0)
        ((fderiv ℝ (fun w ↦ k w 0) z_star).comp (-(ContinuousLinearMap.id ℝ _))) 0 := by
      have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ z_star - z)
          (-(ContinuousLinearMap.id ℝ _)) 0 := by
        convert (hasFDerivAt_const z_star (0 : EuclideanSpace ℝ ι)).sub
          (hasFDerivAt_id (0 : EuclideanSpace ℝ ι)) using 1
        · rfl
        · simp
      have hd := (hk_diff 0 z_star).hasFDerivAt
      rw [show z_star = z_star - (0 : EuclideanSpace ℝ ι) from (sub_zero z_star).symm] at hd
      convert hd.comp (0 : EuclideanSpace ℝ ι) hsub using 1
      · rfl
      · simp
    rw [heq, hhas.fderiv]
    simp [hdf_z]
  have hswap_val :
      derivGPMeanSwap k Z lam Y (fun _ : Fin 1 ↦ z_star) (0, Sum.inr j) =
        (1 + lam ^ 2)⁻¹ * Real.exp (-(1 / 2 : ℝ)) := by
    rw [derivGPMeanSwap_def, Matrix.mulVec, dotProduct]
    simp_rw [mul_derivValueProj_apply]
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      derivKernelGramSwap_apply, derivKernelBlockSwap_inr_inl,
      hreg_inv, Matrix.smul_mulVec, Matrix.one_mulVec]
    change fderiv ℝ (fun z ↦ k z_star z) (Z 0) (EuclideanSpace.single j 1) *
        ((1 + lam ^ 2)⁻¹ * Y 0) = (1 + lam ^ 2)⁻¹ * Real.exp (-(1 / 2 : ℝ))
    rw [show Z 0 = 0 from rfl, show Y 0 = 1 from rfl, hdf_0]
    ring
  have htrue_val :
      fderiv ℝ (gpRegMean k Z lam Y) z_star (EuclideanSpace.single j 1) =
        -((1 + lam ^ 2)⁻¹ * Real.exp (-(1 / 2 : ℝ))) := by
    rw [fderiv_gpRegMean_apply_single (rbfKernel_symm (1 / 2)) hk_diff Z lam Y z_star j,
      derivGPMean_def, Matrix.mulVec, dotProduct]
    simp_rw [mul_derivValueProj_apply]
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      derivKernelGram_apply, derivKernelBlock_inr_inl,
      hreg_inv, Matrix.smul_mulVec, Matrix.one_mulVec]
    change fderiv ℝ (fun z ↦ k z (Z 0)) z_star (EuclideanSpace.single j 1) *
        ((1 + lam ^ 2)⁻¹ * Y 0) = -((1 + lam ^ 2)⁻¹ * Real.exp (-(1 / 2 : ℝ)))
    rw [show Z 0 = 0 from rfl, show Y 0 = 1 from rfl, hdf_z]
    ring
  refine ⟨by rw [hswap_val, htrue_val, neg_neg], ?_⟩
  rw [hswap_val, htrue_val]
  have hpos : 0 < (1 + lam ^ 2)⁻¹ * Real.exp (-(1 / 2 : ℝ)) :=
    mul_pos (inv_pos.mpr (by positivity)) (Real.exp_pos _)
  linarith

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for `derivGPCov` with `rbfKernel (1 / 2)`:
the posterior derivative covariance matrix is positive semidefinite and has strictly positive
value variance at a non-training point. -/
theorem exists_nontrivial_derivGPCov_finTwo :
    ∃ (Z : Fin 1 → EuclideanSpace ℝ (Fin 2)) (Z_star : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (lam : ℝ),
      0 < lam ∧
      (derivGPCov (rbfKernel (1 / 2)) Z lam Z_star Z_star).PosSemidef ∧
      0 < derivGPCov (rbfKernel (1 / 2)) Z lam Z_star Z_star (0, Sum.inl ()) (0, Sum.inl ()) := by
  let Z : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let Z_star : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
  have hcd : ContDiff ℝ 2 (Function.uncurry (rbfKernel (V := EuclideanSpace ℝ (Fin 2)) (1 / 2))) :=
    (contDiff_rbfKernel (V := EuclideanSpace ℝ (Fin 2)) (1 / 2)).of_le (by simp)
  have hpsd := posSemidef_derivGPCov (posSemidef_rbfKernel (by norm_num)) hcd Z one_ne_zero Z_star
  refine ⟨Z, Z_star, 1, zero_lt_one, hpsd, ?_⟩
  have hproj := congrFun (congrFun
    (transpose_derivValueProj_mul_derivGPCov_mul (rbfKernel_symm (1 / 2)) Z (1 : ℝ) Z_star
      Z_star) 0) 0
  have heq : ((derivValueProj (Fin 2) (Fin 1))ᵀ *
      derivGPCov (rbfKernel (1 / 2)) Z 1 Z_star Z_star * derivValueProj (Fin 2) (Fin 1)) 0 0 =
      derivGPCov (rbfKernel (1 / 2)) Z 1 Z_star Z_star (0, Sum.inl ()) (0, Sum.inl ()) := by
    rw [Matrix.mul_assoc (derivValueProj (Fin 2) (Fin 1))ᵀ,
      transpose_derivValueProj_mul_apply, mul_derivValueProj_apply]
  rw [heq, gpRegBatchCov_apply] at hproj
  rw [hproj]
  change 0 < gpRegVar (rbfKernel (1 / 2)) Z 1 (Z_star 0)
  have hreg : regKernelGram (rbfKernel (1 / 2)) Z 1 =
      (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [regKernelGram_apply, Z]; norm_num
  have hinv : (regKernelGram (rbfKernel (1 / 2)) Z 1)⁻¹ =
      (2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hreg]
    exact Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp)
  have hnorm : ‖(0 : EuclideanSpace ℝ (Fin 2)) - Z_star 0‖ ^ 2 = 1 := by
    rw [zero_sub, norm_neg, EuclideanSpace.norm_sq_eq]; simp [Z_star, Fin.sum_univ_two]
  have hkzx : kernelVec (rbfKernel (1 / 2)) Z (Z_star 0) 0 = Real.exp (-(1 / 2 : ℝ)) := by
    rw [kernelVec_apply, rbfKernel_def, show Z 0 = 0 from rfl, hnorm]; ring_nf
  have hval : gpRegVar (rbfKernel (1 / 2)) Z 1 (Z_star 0) =
      1 - (1 / 2 : ℝ) * Real.exp (-1) := by
    rw [gpRegVar_def, gpRegCov_def, gpDualWeights_def, hinv]
    simp only [rbfKernel_self, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, hkzx]
    have hmul : Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) = Real.exp (-1) := by
      rw [← Real.exp_add]; ring_nf
    linarith
  rw [hval]
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

end SwappedCounterexamples

end ProbabilityTheory
