/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.LogSobolev.BakryEmery
public import PaperLib.Probability.MarkovChain.ProximalSampler
public import PaperLib.Probability.StatisticalMechanics.IsingGlauber
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp

/-!
# Ising Proximal Sampler: Gaussian Channel, Marginal Log-Concavity, and Entropy Decomposition

This module builds the restricted Gaussian dynamics (proximal sampler) decomposition for the
finite Ising Gibbs measure $\mu_{J, h}(\sigma) \propto \exp(\frac{1}{2}\langle x, J x \rangle +
\langle h, x \rangle)$ on Boolean spin configurations $\sigma : V \to \mathrm{Bool}$ (with spin
vector $x_i = s(\sigma_i) \in \{-1, +1\}$) whenever $0 \preceq J \preceq (1 - \delta) I_V$ with
$\delta \in (0, 1]$, following Chen and Eldan (FOCS 2022).

## Main definitions

* `PaperLib.Probability.MarkovChain.isingCouplingSqrt`: symmetric positive-semidefinite matrix
  square root $S = J^{1/2}$ for $J \succeq 0$.
* `PaperLib.Probability.MarkovChain.isingSpinVec`: Euclidean spin embedding
  $\sigma \mapsto (s(\sigma_i))_{i \in V} \in \mathbb{R}^V$.
* `PaperLib.Probability.MarkovChain.isingForwardDensity`,
  `PaperLib.Probability.MarkovChain.isingForwardKernel`,
  `PaperLib.Probability.MarkovChain.isingYDensity`,
  `PaperLib.Probability.MarkovChain.isingYMeasure`: forward Gaussian channel
  $Y \mid (X = x) \sim \mathcal{N}(S x, I_V)$ and its marginal law $m_Y$.
* `PaperLib.Probability.MarkovChain.isingCondProb`,
  `PaperLib.Probability.MarkovChain.isingCondMeasure`,
  `PaperLib.Probability.MarkovChain.isingBackwardKernel`: backward restricted Gaussian oracle
  $\mu_y$ (product measure on spins given $Y = y$).
* `PaperLib.Probability.MarkovChain.isingProximalKernel`,
  `PaperLib.Probability.MarkovChain.isingProximalTransProb`,
  `PaperLib.Probability.MarkovChain.isingProximalOp`,
  `PaperLib.Probability.MarkovChain.isingYPotential`,
  `PaperLib.Probability.MarkovChain.isingCondExpect`: one-step proximal sampler Markov kernel,
  operator, marginal $Y$-potential $U$, and conditional expectation $g(y) = \mathbb{E}_{\mu_y}[f]$.

## Main results

* `PaperLib.Probability.MarkovChain.isingYMeasure_eq_tilted`,
  `PaperLib.Probability.MarkovChain.isingCondProb_eq_prod`,
  `PaperLib.Probability.MarkovChain.isingProximal_posDef_changeOfVariables`: Gaussian tilt
  representation of $m_Y$, product factorization of $\mu_y$, and classical $J^{-1}$-proximal
  equivalence for $J \succ 0$.
* `PaperLib.Probability.MarkovChain.isingProximalKernel_reversible`,
  `PaperLib.Probability.MarkovChain.isingProximalKernel_invariant`: reversibility and stationarity
  of the Ising proximal sampler with respect to `isingGibbsMeasure 1 J h`.
* `PaperLib.Probability.MarkovChain.logSobolevInequality_isingYMeasure`: $\delta$-strong convexity
  of $U$ and Bakry–Émery $\mathrm{LSI}(1/\delta)$ for $m_Y$.
* `PaperLib.Probability.MarkovChain.entropy_isingGibbsMeasure_eq_add`,
  `PaperLib.Probability.MarkovChain.entropy_isingProximalOp_le`: law of total entropy and backward
  data-processing inequality.

## References

* Y. Chen and R. Eldan, "Localization Schemes: A Framework for Proving Mixing Bounds for Markov
  Chains", *2022 IEEE 63rd Annual Symposium on Foundations of Computer Science (FOCS)*, 2022,
  110–122.
* D. Bakry and M. Émery, "Diffusions hypercontractives", *Séminaire de Probabilités XIX*, Lecture
  Notes in Math. **1123**, Springer, 1985, 177–206, `doi:10.1007/bfb0075847`.
* D. Bakry, I. Gentil, and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Grundlehren math. Wiss. **348**, Springer, 2014, `doi:10.1007/978-3-319-00227-9`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Finset Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Matrix MatrixOrder NNReal Topology

namespace PaperLib.Probability.MarkovChain

/-! ### 1. Matrix Square Root, Ising Measure, and Restricted Gaussian Dynamics -/

section MatrixSqrt

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Symmetric positive-semidefinite matrix square root $S = J^{1/2}$ of a real symmetric
positive-semidefinite matrix $J \in \mathbb{R}^{V \times V}$, defined via continuous functional
calculus `CFC.sqrt J`. -/
@[expose] def isingCouplingSqrt (J : Matrix V V ℝ) : Matrix V V ℝ :=
  CFC.sqrt J

/-- Definitional unfolding of `isingCouplingSqrt`. -/
theorem isingCouplingSqrt_def (J : Matrix V V ℝ) :
    isingCouplingSqrt J = CFC.sqrt J := rfl

/-- `isingCouplingSqrt J` is positive semidefinite for every `J : Matrix V V ℝ`. -/
theorem posSemidef_isingCouplingSqrt (J : Matrix V V ℝ) :
    (isingCouplingSqrt J).PosSemidef :=
  Matrix.LE.le.posSemidef (CFC.sqrt_nonneg J)

/-- `isingCouplingSqrt J` is Hermitian. -/
theorem isHermitian_isingCouplingSqrt (J : Matrix V V ℝ) :
    (isingCouplingSqrt J).IsHermitian :=
  (posSemidef_isingCouplingSqrt J).isHermitian

/-- `isingCouplingSqrt J` is symmetric ($S^\top = S$). -/
theorem transpose_isingCouplingSqrt (J : Matrix V V ℝ) :
    (isingCouplingSqrt J)ᵀ = isingCouplingSqrt J := by
  simpa using (isHermitian_isingCouplingSqrt J).eq

/-- Squaring `isingCouplingSqrt J` recovers `J` whenever `J.PosSemidef`. -/
theorem isingCouplingSqrt_mul_self {J : Matrix V V ℝ} (hJ : J.PosSemidef) :
    isingCouplingSqrt J * isingCouplingSqrt J = J :=
  CFC.sqrt_mul_sqrt_self J hJ.nonneg

private lemma toEuclideanCLM_ofLp_eq_mulVec (A : Matrix V V ℝ) (v : EuclideanSpace ℝ V) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A v).ofLp = A *ᵥ v.ofLp := rfl

private lemma inner_toEuclideanCLM_eq_dotProduct (A : Matrix V V ℝ) (u v : EuclideanSpace ℝ V) :
    ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫_ℝ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, toEuclideanCLM_ofLp_eq_mulVec,
    dotProduct_comm]

/-- Norm-squared identity $\|S v\|_2^2 = \langle v, J v \rangle$ for $S = J^{1/2}$ when
$J \succeq 0$. -/
theorem norm_toEuclideanCLM_isingCouplingSqrt_sq {J : Matrix V V ℝ} (hJ : J.PosSemidef)
    (v : EuclideanSpace ℝ V) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) v‖ ^ 2 =
      ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) J v⟫_ℝ := by
  set S := isingCouplingSqrt J
  have hS_sym : Sᵀ = S := transpose_isingCouplingSqrt J
  have hSS : S * S = J := isingCouplingSqrt_mul_self hJ
  have hmul : S *ᵥ (S *ᵥ v.ofLp) = (S * S) *ᵥ v.ofLp := by rw [Matrix.mulVec_mulVec]
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    toEuclideanCLM_ofLp_eq_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose,
    hS_sym, dotProduct_comm, hmul, hSS, inner_toEuclideanCLM_eq_dotProduct]

/-- Loewner upper-bound consequence: if $0 \preceq J \preceq (1 - \delta) I_V$, then
$\|S v\|_2^2 \le (1 - \delta) \|v\|_2^2$ for all $v \in \mathbb{R}^V$. -/
theorem norm_toEuclideanCLM_isingCouplingSqrt_sq_le {J : Matrix V V ℝ} (hJ : J.PosSemidef)
    {δ : ℝ} (hJ_ub : J ≤ (1 - δ) • (1 : Matrix V V ℝ)) (v : EuclideanSpace ℝ V) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) v‖ ^ 2 ≤ (1 - δ) * ‖v‖ ^ 2 := by
  rw [norm_toEuclideanCLM_isingCouplingSqrt_sq hJ v]
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hJ_ub)).2 v.ofLp
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hpsd
  have hvv : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hvv] at hpsd
  rw [inner_toEuclideanCLM_eq_dotProduct]
  linarith

/-- Existential matrix square root and norm bound (Lemma 1): for any symmetric PSD matrix
$J \succeq 0$, there exists symmetric PSD $S$ with $S^2 = J$ and
$\|S v\|_2^2 = \langle v, J v \rangle$. -/
theorem exists_isingCouplingSqrt {J : Matrix V V ℝ} (hJ : J.PosSemidef) :
    ∃ S : Matrix V V ℝ, Sᵀ = S ∧ S.PosSemidef ∧ S * S = J ∧
      ∀ v : EuclideanSpace ℝ V,
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S v‖ ^ 2 =
          ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) J v⟫_ℝ :=
  ⟨isingCouplingSqrt J, transpose_isingCouplingSqrt J, posSemidef_isingCouplingSqrt J,
    isingCouplingSqrt_mul_self hJ, norm_toEuclideanCLM_isingCouplingSqrt_sq hJ⟩

end MatrixSqrt

section SpinVec

/-- Euclidean $\{-1, +1\}^V$ spin embedding $\sigma \mapsto (s(\sigma_i))_{i \in V}$ into
`EuclideanSpace ℝ V`. -/
@[expose] def isingSpinVec {V : Type*} (σ : V → Bool) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun i ↦ isingSpin (σ i))

/-- Coordinate evaluation of `isingSpinVec`. -/
@[simp] theorem isingSpinVec_apply {V : Type*} (σ : V → Bool) (i : V) :
    isingSpinVec σ i = isingSpin (σ i) := rfl

/-- Squared Euclidean norm of any $\{-1, +1\}^V$ spin vector equals $|V|$. -/
theorem norm_isingSpinVec_sq {V : Type*} [Fintype V] (σ : V → Bool) :
    ‖isingSpinVec σ‖ ^ 2 = (Fintype.card V : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [isingSpin_sq]

end SpinVec

section IsingProximalDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Inner-product representation of `isingBoltzmannWeight 1 J h`:
$w_{1, J, h}(\sigma) = \exp(\frac{1}{2}\langle x, J x \rangle + \langle h, x \rangle)$
for $x = \mathrm{isingSpinVec}\,\sigma$. -/
theorem isingBoltzmannWeight_one_eq_exp_inner
    (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool) :
    isingBoltzmannWeight 1 J h σ =
      Real.exp ((1 / 2 : ℝ) *
          ⟪isingSpinVec σ, Matrix.toEuclideanCLM (𝕜 := ℝ) J (isingSpinVec σ)⟫_ℝ +
        ⟪WithLp.toLp 2 h, isingSpinVec σ⟫_ℝ) := by
  rw [isingBoltzmannWeight_def, isingHamiltonian_def]
  congr 1
  rw [inner_toEuclideanCLM_eq_dotProduct, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp only [dotProduct, Matrix.mulVec, isingSpinVec_apply]
  have hquad : (∑ i : V, isingSpin (σ i) * ∑ j : V, J i j * isingSpin (σ j)) =
      ∑ i : V, ∑ j : V, J i j * isingSpin (σ i) * isingSpin (σ j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hlin : (∑ i : V, isingSpin (σ i) * h i) = ∑ i : V, h i * isingSpin (σ i) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hquad, hlin]
  ring

/-- Inner-product representation of the Ising Gibbs probability mass `isingGibbsVec 1 J h σ`. -/
theorem isingGibbsVec_eq_exp_inner
    (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool) :
    isingGibbsVec 1 J h σ =
      Real.exp ((1 / 2 : ℝ) *
          ⟪isingSpinVec σ, Matrix.toEuclideanCLM (𝕜 := ℝ) J (isingSpinVec σ)⟫_ℝ +
        ⟪WithLp.toLp 2 h, isingSpinVec σ⟫_ℝ) / isingPartition 1 J h := by
  rw [isingGibbsVec_def, isingBoltzmannWeight_one_eq_exp_inner]

/-- Forward Gaussian channel density $\gamma_V(y - S x)$ on $\mathbb{R}^V$ for $S = J^{1/2}$ and
spin configuration $\sigma$ with $x = \mathrm{isingSpinVec}\,\sigma$. -/
@[expose] def isingForwardDensity (J : Matrix V V ℝ) (σ : V → Bool)
    (y : EuclideanSpace ℝ V) : ℝ :=
  isotropicGaussianDensity 1
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) (isingSpinVec σ)) y

/-- Explicit formula for `isingForwardDensity`. -/
theorem isingForwardDensity_apply (J : Matrix V V ℝ) (σ : V → Bool) (y : EuclideanSpace ℝ V) :
    isingForwardDensity J σ y =
      (2 * Real.pi) ^ (-(Fintype.card V : ℝ) / 2) *
        Real.exp (-‖y - Matrix.toEuclideanCLM (𝕜 := ℝ)
          (isingCouplingSqrt J) (isingSpinVec σ)‖ ^ 2 / 2) := by
  rw [isingForwardDensity, isotropicGaussianDensity_apply, finrank_euclideanSpace]
  ring_nf

/-- Strict positivity of `isingForwardDensity`. -/
theorem isingForwardDensity_pos (J : Matrix V V ℝ) (σ : V → Bool) (y : EuclideanSpace ℝ V) :
    0 < isingForwardDensity J σ y :=
  isotropicGaussianDensity_pos zero_lt_one _ y

/-- Continuity of `y ↦ isingForwardDensity J σ y`. -/
@[fun_prop] theorem continuous_isingForwardDensity (J : Matrix V V ℝ) (σ : V → Bool) :
    Continuous (isingForwardDensity J σ) :=
  (continuous_isotropicGaussianDensity 1).comp (continuous_const.prodMk continuous_id)

/-- Integrability of `y ↦ isingForwardDensity J σ y` against Lebesgue measure on $\mathbb{R}^V$. -/
theorem integrable_isingForwardDensity (J : Matrix V V ℝ) (σ : V → Bool) :
    Integrable (isingForwardDensity J σ) :=
  integrable_isotropicGaussianDensity zero_lt_one _

/-- Total integral of `y ↦ isingForwardDensity J σ y` equals $1$. -/
theorem integral_isingForwardDensity (J : Matrix V V ℝ) (σ : V → Bool) :
    ∫ y : EuclideanSpace ℝ V, isingForwardDensity J σ y = 1 :=
  integral_isotropicGaussianDensity zero_lt_one _

/-- Forward Markov kernel $F : \Omega_V \leadsto \mathbb{R}^V$ sending $\sigma$ to
$\mathcal{N}(S x, I_V)$. -/
@[expose] def isingForwardKernel (J : Matrix V V ℝ) : Kernel (V → Bool) (EuclideanSpace ℝ V) :=
  Kernel.ofFunOfCountable fun σ ↦
    isotropicGaussianMeasure 1
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) (isingSpinVec σ))

/-- Pointwise evaluation of `isingForwardKernel`. -/
@[simp] theorem isingForwardKernel_apply (J : Matrix V V ℝ) (σ : V → Bool) :
    isingForwardKernel J σ =
      isotropicGaussianMeasure 1
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) (isingSpinVec σ)) := rfl

/-- `isingForwardKernel J` is a Markov kernel. -/
instance isMarkovKernel_isingForwardKernel (J : Matrix V V ℝ) :
    IsMarkovKernel (isingForwardKernel J) :=
  ⟨fun σ ↦ by
    rw [isingForwardKernel_apply]
    exact isProbabilityMeasure_isotropicGaussianMeasure zero_lt_one _⟩

/-- Marginal $Y$-density $p_Y(y) = \sum_{\sigma} \mu(\sigma) \gamma_V(y - S x)$ on
$\mathbb{R}^V$. -/
@[expose] def isingYDensity (J : Matrix V V ℝ) (h : V → ℝ) (y : EuclideanSpace ℝ V) : ℝ :=
  ∑ σ : V → Bool, isingGibbsVec 1 J h σ * isingForwardDensity J σ y

/-- `isingYDensity` is strictly positive everywhere on $\mathbb{R}^V$. -/
theorem isingYDensity_pos (J : Matrix V V ℝ) (h : V → ℝ) (y : EuclideanSpace ℝ V) :
    0 < isingYDensity J h y :=
  Finset.sum_pos (fun σ _ ↦ mul_pos (isingGibbsVec_pos 1 J h σ)
    (isingForwardDensity_pos J σ y)) Finset.univ_nonempty

/-- Continuity of `isingYDensity J h`. -/
@[fun_prop] theorem continuous_isingYDensity (J : Matrix V V ℝ) (h : V → ℝ) :
    Continuous (isingYDensity J h) := by
  unfold isingYDensity
  fun_prop

/-- Integrability of `isingYDensity J h` against Lebesgue measure on $\mathbb{R}^V$. -/
theorem integrable_isingYDensity (J : Matrix V V ℝ) (h : V → ℝ) :
    Integrable (isingYDensity J h) :=
  integrable_finsetSum Finset.univ fun σ _ ↦ (integrable_isingForwardDensity J σ).const_mul _

/-- Total integral of `isingYDensity J h` equals $1$. -/
theorem integral_isingYDensity (J : Matrix V V ℝ) (h : V → ℝ) :
    ∫ y : EuclideanSpace ℝ V, isingYDensity J h y = 1 := by
  simp only [isingYDensity]
  rw [integral_finsetSum Finset.univ
    fun σ _ ↦ (integrable_isingForwardDensity J σ).const_mul _]
  simp only [integral_const_mul, integral_isingForwardDensity, mul_one]
  exact sum_isingGibbsVec_eq_one 1 J h

/-- Marginal $Y$-probability measure $m_Y = p_Y \, \mathrm{d}y$ on $\mathbb{R}^V$. -/
@[expose] def isingYMeasure (J : Matrix V V ℝ) (h : V → ℝ) : Measure (EuclideanSpace ℝ V) :=
  volume.withDensity fun y ↦ ENNReal.ofReal (isingYDensity J h y)

/-- `isingYMeasure J h` is a probability measure on $\mathbb{R}^V$. -/
instance isProbabilityMeasure_isingYMeasure (J : Matrix V V ℝ) (h : V → ℝ) :
    IsProbabilityMeasure (isingYMeasure J h) := by
  refine ⟨?_⟩
  rw [isingYMeasure, withDensity_apply _ .univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_isingYDensity J h)
    (ae_of_all _ fun y ↦ (isingYDensity_pos J h y).le), integral_isingYDensity, ENNReal.ofReal_one]

/-- Pushing `isingGibbsMeasure 1 J h` forward along `isingForwardKernel J` yields
`isingYMeasure J h`. -/
theorem isingYMeasure_eq_comp (J : Matrix V V ℝ) (h : V → ℝ) :
    isingYMeasure J h = isingForwardKernel J ∘ₘ isingGibbsMeasure 1 J h := by
  ext s hs
  rw [isingYMeasure, withDensity_apply _ hs,
    Measure.bind_apply hs (isingForwardKernel J).aemeasurable]
  have hmeas_sum : ∀ σ : V → Bool, Measurable fun y ↦ ENNReal.ofReal (isingForwardDensity J σ y) :=
    fun σ ↦ ENNReal.measurable_ofReal.comp (continuous_isingForwardDensity J σ).measurable
  have hlint : ∫⁻ σ : V → Bool, isingForwardKernel J σ s ∂isingGibbsMeasure 1 J h =
      ∑ σ : V → Bool, isingGibbsMeasure 1 J h {σ} *
        ∫⁻ y in s, ENNReal.ofReal (isingForwardDensity J σ y) := by
    rw [lintegral_fintype]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      rw [isingForwardKernel_apply, isotropicGaussianMeasure_apply _ _ hs, mul_comm]; rfl
  rw [hlint]
  have hrhs : (∫⁻ y in s, ENNReal.ofReal (isingYDensity J h y)) =
      ∑ σ : V → Bool, ENNReal.ofReal (isingGibbsVec 1 J h σ) *
        ∫⁻ y in s, ENNReal.ofReal (isingForwardDensity J σ y) := by
    simp_rw [isingYDensity]
    have hrewrite : ∀ y,
        ENNReal.ofReal (∑ σ : V → Bool, isingGibbsVec 1 J h σ * isingForwardDensity J σ y) =
        ∑ σ : V → Bool, ENNReal.ofReal (isingGibbsVec 1 J h σ) *
          ENNReal.ofReal (isingForwardDensity J σ y) := fun y ↦ by
      rw [ENNReal.ofReal_sum_of_nonneg fun σ _ ↦
        mul_nonneg (isingGibbsVec_nonneg 1 J h σ) (isingForwardDensity_pos J σ y).le]
      exact Finset.sum_congr rfl fun σ _ ↦ ENNReal.ofReal_mul (isingGibbsVec_nonneg 1 J h σ)
    simp_rw [hrewrite]
    rw [lintegral_finsetSum _ fun σ _ ↦ ((hmeas_sum σ).const_mul _)]
    exact Finset.sum_congr rfl fun σ _ ↦ lintegral_const_mul _ (hmeas_sum σ)
  rw [hrhs]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [isingGibbsMeasure_singleton, isingGibbsVec_def]

/-- Conditional spin probability $\mu_y(\sigma) = \mu(\sigma) \gamma_V(y - S x) / p_Y(y)$. -/
@[expose] def isingCondProb (J : Matrix V V ℝ) (h : V → ℝ) (y : EuclideanSpace ℝ V)
    (σ : V → Bool) : ℝ :=
  isingGibbsVec 1 J h σ * isingForwardDensity J σ y / isingYDensity J h y

/-- Strict positivity of $\mu_y(\sigma)$ for all $y \in \mathbb{R}^V$ and $\sigma$. -/
theorem isingCondProb_pos (J : Matrix V V ℝ) (h : V → ℝ) (y : EuclideanSpace ℝ V)
    (σ : V → Bool) : 0 < isingCondProb J h y σ :=
  div_pos (mul_pos (isingGibbsVec_pos 1 J h σ) (isingForwardDensity_pos J σ y))
    (isingYDensity_pos J h y)

/-- Nonnegativity of $\mu_y(\sigma)$. -/
theorem isingCondProb_nonneg (J : Matrix V V ℝ) (h : V → ℝ) (y : EuclideanSpace ℝ V)
    (σ : V → Bool) : 0 ≤ isingCondProb J h y σ :=
  (isingCondProb_pos J h y σ).le

/-- Normalization $\sum_\sigma \mu_y(\sigma) = 1$ for every $y \in \mathbb{R}^V$. -/
theorem sum_isingCondProb (J : Matrix V V ℝ) (h : V → ℝ) (y : EuclideanSpace ℝ V) :
    ∑ σ : V → Bool, isingCondProb J h y σ = 1 := by
  simp only [isingCondProb, ← Finset.sum_div]
  change (isingYDensity J h y) / (isingYDensity J h y) = 1
  exact div_self (isingYDensity_pos J h y).ne'

/-- Upper bound `isingCondProb J h y σ ≤ 1`. -/
theorem isingCondProb_le_one (J : Matrix V V ℝ) (h : V → ℝ) (y : EuclideanSpace ℝ V)
    (σ : V → Bool) : isingCondProb J h y σ ≤ 1 :=
  (Finset.single_le_sum (fun τ _ ↦ isingCondProb_nonneg J h y τ) (Finset.mem_univ σ)).trans_eq
    (sum_isingCondProb J h y)

/-- Continuity of `y ↦ isingCondProb J h y σ`. -/
@[fun_prop] theorem continuous_isingCondProb (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool) :
    Continuous fun y ↦ isingCondProb J h y σ :=
  (continuous_const.mul (continuous_isingForwardDensity J σ)).div
    (continuous_isingYDensity J h) fun y ↦ (isingYDensity_pos J h y).ne'

/-- Conditional product measure $\mu_y$ on Boolean spin configurations `V → Bool`. -/
@[expose] def isingCondMeasure (J : Matrix V V ℝ) (h : V → ℝ) (y : EuclideanSpace ℝ V) :
    Measure (V → Bool) :=
  Measure.count.withDensity fun σ ↦ ENNReal.ofReal (isingCondProb J h y σ)

/-- Singleton mass of `isingCondMeasure J h y`. -/
@[simp] theorem isingCondMeasure_singleton (J : Matrix V V ℝ) (h : V → ℝ)
    (y : EuclideanSpace ℝ V) (σ : V → Bool) :
    isingCondMeasure J h y {σ} = ENNReal.ofReal (isingCondProb J h y σ) := by
  rw [isingCondMeasure, withDensity_apply _ (measurableSet_singleton σ), Measure.restrict_singleton,
    Measure.count_singleton, one_smul, lintegral_dirac]

/-- Real singleton mass of `isingCondMeasure J h y`. -/
@[simp] theorem isingCondMeasure_real_singleton (J : Matrix V V ℝ) (h : V → ℝ)
    (y : EuclideanSpace ℝ V) (σ : V → Bool) :
    (isingCondMeasure J h y).real {σ} = isingCondProb J h y σ := by
  rw [Measure.real, isingCondMeasure_singleton,
    ENNReal.toReal_ofReal (isingCondProb_nonneg J h y σ)]

/-- `isingCondMeasure J h y` is a probability measure for every $y \in \mathbb{R}^V$. -/
instance isProbabilityMeasure_isingCondMeasure (J : Matrix V V ℝ) (h : V → ℝ)
    (y : EuclideanSpace ℝ V) : IsProbabilityMeasure (isingCondMeasure J h y) := by
  refine ⟨?_⟩
  rw [isingCondMeasure, withDensity_apply _ .univ, Measure.restrict_univ, lintegral_fintype]
  have hsum : (∑ σ : V → Bool, ENNReal.ofReal (isingCondProb J h y σ) * Measure.count {σ}) =
      ENNReal.ofReal (∑ σ : V → Bool, isingCondProb J h y σ) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun σ _ ↦ isingCondProb_nonneg J h y σ]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Measure.count_singleton, mul_one]
  rw [hsum, sum_isingCondProb, ENNReal.ofReal_one]

/-- Expectation under `isingCondMeasure J h y` as a finite sum. -/
theorem integral_isingCondMeasure (J : Matrix V V ℝ) (h : V → ℝ) (y : EuclideanSpace ℝ V)
    (f : (V → Bool) → ℝ) :
    ∫ σ : V → Bool, f σ ∂isingCondMeasure J h y = ∑ σ : V → Bool, isingCondProb J h y σ * f σ := by
  rw [integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [smul_eq_mul, isingCondMeasure_real_singleton]

/-- Backward restricted Gaussian oracle Markov kernel $B : \mathbb{R}^V \leadsto \Omega_V$. -/
@[expose] def isingBackwardKernel (J : Matrix V V ℝ) (h : V → ℝ) :
    Kernel (EuclideanSpace ℝ V) (V → Bool) :=
  Kernel.withDensity (Kernel.const (EuclideanSpace ℝ V) Measure.count)
    fun y σ ↦ ENNReal.ofReal (isingCondProb J h y σ)

private lemma measurable_isingCondProb_uncurry (J : Matrix V V ℝ) (h : V → ℝ) :
    Measurable (Function.uncurry fun (y : EuclideanSpace ℝ V) (σ : V → Bool) ↦
      ENNReal.ofReal (isingCondProb J h y σ)) := by
  refine ENNReal.measurable_ofReal.comp fun s hs ↦ ?_
  have hpre : (Function.uncurry fun y σ ↦ isingCondProb J h y σ) ⁻¹' s =
      ⋃ σ : V → Bool, ((fun y ↦ isingCondProb J h y σ) ⁻¹' s) ×ˢ ({σ} : Set (V → Bool)) := by
    ext ⟨y, σ⟩; simp
  change MeasurableSet ((Function.uncurry fun y σ ↦ isingCondProb J h y σ) ⁻¹' s)
  rw [hpre]
  exact MeasurableSet.iUnion fun σ ↦
    ((continuous_isingCondProb J h σ).measurable hs).prod (measurableSet_singleton σ)

/-- Pointwise evaluation of `isingBackwardKernel J h` equals `isingCondMeasure J h y`. -/
@[simp] theorem isingBackwardKernel_apply (J : Matrix V V ℝ) (h : V → ℝ)
    (y : EuclideanSpace ℝ V) : isingBackwardKernel J h y = isingCondMeasure J h y := by
  rw [isingBackwardKernel, Kernel.withDensity_apply _ (measurable_isingCondProb_uncurry J h),
    Kernel.const_apply, isingCondMeasure]

/-- `isingBackwardKernel J h` is a Markov kernel. -/
instance isMarkovKernel_isingBackwardKernel (J : Matrix V V ℝ) (h : V → ℝ) :
    IsMarkovKernel (isingBackwardKernel J h) :=
  ⟨fun y ↦ by rw [isingBackwardKernel_apply]; infer_instance⟩

/-- One-step Ising proximal sampler / restricted Gaussian dynamics Markov kernel $P = B \circ F$. -/
@[expose] def isingProximalKernel (J : Matrix V V ℝ) (h : V → ℝ) :
    Kernel (V → Bool) (V → Bool) :=
  isingBackwardKernel J h ∘ₖ isingForwardKernel J

/-- `isingProximalKernel J h` is a Markov kernel. -/
instance isMarkovKernel_isingProximalKernel (J : Matrix V V ℝ) (h : V → ℝ) :
    IsMarkovKernel (isingProximalKernel J h) := by
  rw [isingProximalKernel]; infer_instance

/-- Explicit transition probabilities $P(x, x') = \int_{\mathbb{R}^V} \gamma_V(y - S x)
\mu_y(x') \, \mathrm{d}y$ of the Ising proximal sampler. -/
@[expose] def isingProximalTransProb (J : Matrix V V ℝ) (h : V → ℝ) (σ σ' : V → Bool) : ℝ :=
  ∫ y : EuclideanSpace ℝ V, isingForwardDensity J σ y * isingCondProb J h y σ'

/-- Definitional unfolding of `isingProximalTransProb`. -/
theorem isingProximalTransProb_def (J : Matrix V V ℝ) (h : V → ℝ) (σ σ' : V → Bool) :
    isingProximalTransProb J h σ σ' =
      ∫ y : EuclideanSpace ℝ V, isingForwardDensity J σ y * isingCondProb J h y σ' := rfl

/-- One-step Markov operator $(P f)(x) = \sum_{x'} P(x, x') f(x')$ of the Ising proximal
sampler. -/
@[expose] def isingProximalOp (J : Matrix V V ℝ) (h : V → ℝ) (f : (V → Bool) → ℝ)
    (σ : V → Bool) : ℝ :=
  ∑ σ' : V → Bool, isingProximalTransProb J h σ σ' * f σ'

/-- Definitional unfolding of `isingProximalOp`. -/
theorem isingProximalOp_def (J : Matrix V V ℝ) (h : V → ℝ) (f : (V → Bool) → ℝ)
    (σ : V → Bool) :
    isingProximalOp J h f σ = ∑ σ' : V → Bool, isingProximalTransProb J h σ σ' * f σ' := rfl

/-- Integrability of the transition-probability integrand `y ↦ γ_V(y - S x) μ_y(x')`. -/
theorem integrable_isingForwardDensity_mul_isingCondProb (J : Matrix V V ℝ) (h : V → ℝ)
    (σ σ' : V → Bool) :
    Integrable fun y : EuclideanSpace ℝ V ↦ isingForwardDensity J σ y * isingCondProb J h y σ' := by
  refine (integrable_isingForwardDensity J σ).mono' ?_ (.of_forall fun y ↦ ?_)
  · exact ((continuous_isingForwardDensity J σ).mul
      (continuous_isingCondProb J h σ')).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (isingForwardDensity_pos J σ y).le
      (isingCondProb_nonneg J h y σ'))]
    exact mul_le_of_le_one_right (isingForwardDensity_pos J σ y).le
      (isingCondProb_le_one J h y σ')

/-- Singleton transition mass of `isingProximalKernel J h` equals `ENNReal.ofReal P(σ, σ')`. -/
@[simp] theorem isingProximalKernel_apply_singleton (J : Matrix V V ℝ) (h : V → ℝ)
    (σ σ' : V → Bool) :
    isingProximalKernel J h σ {σ'} = ENNReal.ofReal (isingProximalTransProb J h σ σ') := by
  rw [isingProximalKernel, Kernel.comp_apply' _ _ _ (measurableSet_singleton σ')]
  simp_rw [isingBackwardKernel_apply, isingCondMeasure_singleton, isingForwardKernel_apply,
    isotropicGaussianMeasure_def]
  change (∫⁻ b : EuclideanSpace ℝ V, ENNReal.ofReal (isingCondProb J h b σ')
      ∂volume.withDensity fun y ↦ ENNReal.ofReal (isingForwardDensity J σ y)) =
    ENNReal.ofReal (isingProximalTransProb J h σ σ')
  have hmeas_fwd : Measurable fun y ↦ ENNReal.ofReal (isingForwardDensity J σ y) :=
    ENNReal.measurable_ofReal.comp (continuous_isingForwardDensity J σ).measurable
  have hmeas_cond : Measurable fun y ↦ ENNReal.ofReal (isingCondProb J h y σ') :=
    ENNReal.measurable_ofReal.comp (continuous_isingCondProb J h σ').measurable
  rw [lintegral_withDensity_eq_lintegral_mul _ hmeas_fwd hmeas_cond]
  rw [lintegral_congr fun y ↦ by
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (isingForwardDensity_pos J σ y).le]]
  rw [isingProximalTransProb, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_isingForwardDensity_mul_isingCondProb J h σ σ')
    (.of_forall fun y ↦ mul_nonneg (isingForwardDensity_pos J σ y).le
      (isingCondProb_nonneg J h y σ'))]

/-- Nonnegativity of `isingProximalTransProb`. -/
theorem isingProximalTransProb_nonneg (J : Matrix V V ℝ) (h : V → ℝ) (σ σ' : V → Bool) :
    0 ≤ isingProximalTransProb J h σ σ' :=
  integral_nonneg fun y ↦ mul_nonneg (isingForwardDensity_pos J σ y).le
    (isingCondProb_nonneg J h y σ')

/-- Real singleton transition mass of `isingProximalKernel J h`. -/
@[simp] theorem isingProximalKernel_real_singleton (J : Matrix V V ℝ) (h : V → ℝ)
    (σ σ' : V → Bool) :
    (isingProximalKernel J h σ).real {σ'} = isingProximalTransProb J h σ σ' := by
  rw [Measure.real, isingProximalKernel_apply_singleton,
    ENNReal.toReal_ofReal (isingProximalTransProb_nonneg J h σ σ')]

/-- Expectation under `isingProximalKernel J h σ` equals `isingProximalOp J h f σ`. -/
theorem integral_isingProximalKernel (J : Matrix V V ℝ) (h : V → ℝ)
    (f : (V → Bool) → ℝ) (σ : V → Bool) :
    ∫ σ' : V → Bool, f σ' ∂(isingProximalKernel J h σ) = isingProximalOp J h f σ := by
  rw [integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun σ' _ ↦ by rw [smul_eq_mul, isingProximalKernel_real_singleton]

/-- Marginal potential $U(y) = \frac{1}{2}\|y\|_2^2 - \sum_{i \in V} \log\cosh(h_i + (S y)_i)$
governing the auxiliary $Y$-marginal law $m_Y$. -/
@[expose] def isingYPotential (J : Matrix V V ℝ) (h : V → ℝ) (y : EuclideanSpace ℝ V) : ℝ :=
  (1 / 2 : ℝ) * ‖y‖ ^ 2 -
    ∑ i : V, Real.log (Real.cosh (h i +
      Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y i))

/-- Proposition 1(i): joint unnormalized Gibbs–Gaussian factorization
$\mu(x)\gamma_V(y - S x) = (2\pi)^{-n/2} Z^{-1} \exp(-\frac{1}{2}\|y\|_2^2 +
\langle h + S y, x \rangle)$. -/
theorem isingGibbsVec_mul_isingForwardDensity {J : Matrix V V ℝ} (hJ : J.PosSemidef)
    (h : V → ℝ) (σ : V → Bool) (y : EuclideanSpace ℝ V) :
    isingGibbsVec 1 J h σ * isingForwardDensity J σ y =
      ((2 * Real.pi) ^ (-(Fintype.card V : ℝ) / 2) / isingPartition 1 J h) *
        Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2 +
          ⟪WithLp.toLp 2 h + Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y,
            isingSpinVec σ⟫_ℝ) := by
  set S := isingCouplingSqrt J
  set x := isingSpinVec σ
  rw [isingGibbsVec_eq_exp_inner, isingForwardDensity_apply]
  have hySx : ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) S x⟫_ℝ =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) S y, x⟫_ℝ := by
    rw [inner_toEuclideanCLM_eq_dotProduct, dotProduct_mulVec, ← Matrix.mulVec_transpose,
      transpose_isingCouplingSqrt J, dotProduct_comm, ← inner_toEuclideanCLM_eq_dotProduct,
      real_inner_comm]
  have hnorm_sub : ‖y - Matrix.toEuclideanCLM (𝕜 := ℝ) S x‖ ^ 2 =
      ‖y‖ ^ 2 - 2 * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) S y, x⟫_ℝ +
        ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) J x⟫_ℝ := by
    rw [norm_sub_sq_real, hySx, norm_toEuclideanCLM_isingCouplingSqrt_sq hJ x]
  rw [hnorm_sub, inner_add_left]
  calc
    Real.exp ((1 / 2 : ℝ) * ⟪x, (Matrix.toEuclideanCLM (𝕜 := ℝ) J) x⟫_ℝ +
        ⟪WithLp.toLp 2 h, x⟫_ℝ) / isingPartition 1 J h *
        ((2 * Real.pi) ^ (-(Fintype.card V : ℝ) / 2) *
          Real.exp (-(‖y‖ ^ 2 - 2 * ⟪(Matrix.toEuclideanCLM (𝕜 := ℝ) S) y, x⟫_ℝ +
            ⟪x, (Matrix.toEuclideanCLM (𝕜 := ℝ) J) x⟫_ℝ) / 2))
      = ((2 * Real.pi) ^ (-(Fintype.card V : ℝ) / 2) / isingPartition 1 J h) *
          (Real.exp ((1 / 2 : ℝ) * ⟪x, (Matrix.toEuclideanCLM (𝕜 := ℝ) J) x⟫_ℝ +
            ⟪WithLp.toLp 2 h, x⟫_ℝ) *
          Real.exp (-(‖y‖ ^ 2 - 2 * ⟪(Matrix.toEuclideanCLM (𝕜 := ℝ) S) y, x⟫_ℝ +
            ⟪x, (Matrix.toEuclideanCLM (𝕜 := ℝ) J) x⟫_ℝ) / 2)) := by ring
    _ = ((2 * Real.pi) ^ (-(Fintype.card V : ℝ) / 2) / isingPartition 1 J h) *
          Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2 +
            (⟪WithLp.toLp 2 h, x⟫_ℝ + ⟪(Matrix.toEuclideanCLM (𝕜 := ℝ) S) y, x⟫_ℝ)) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma sum_exp_inner_isingSpinVec (u : EuclideanSpace ℝ V) :
    ∑ σ : V → Bool, Real.exp ⟪u, isingSpinVec σ⟫_ℝ =
      (2 : ℝ) ^ Fintype.card V * ∏ i : V, Real.cosh (u i) := by
  have hprod : ∀ σ : V → Bool,
      Real.exp ⟪u, isingSpinVec σ⟫_ℝ = ∏ i : V, Real.exp (u i * isingSpin (σ i)) := fun σ ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    simp only [isingSpinVec_apply, mul_comm (isingSpin _)]
    rw [Real.exp_sum]
  simp_rw [hprod, ← Fintype.prod_sum (fun i (b : Bool) ↦ Real.exp (u i * isingSpin b))]
  have hbool : ∀ i : V, (∑ b : Bool, Real.exp (u i * isingSpin b)) = 2 * Real.cosh (u i) := by
    intro i
    rw [Fintype.sum_bool, isingSpin_true, isingSpin_false, mul_one, mul_neg_one, Real.cosh_eq]
    ring
  simp_rw [hbool, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- Proposition 1(ii)(a): closed form $p_Y(y) = (2\pi)^{-n/2} 2^n Z^{-1} \exp(-U(y))$ for the
marginal $Y$-density whenever $J \succeq 0$. -/
theorem isingYDensity_eq_exp_neg_isingYPotential {J : Matrix V V ℝ} (hJ : J.PosSemidef)
    (h : V → ℝ) (y : EuclideanSpace ℝ V) :
    isingYDensity J h y =
      ((2 * Real.pi) ^ (-(Fintype.card V : ℝ) / 2) * (2 : ℝ) ^ Fintype.card V /
        isingPartition 1 J h) * Real.exp (-isingYPotential J h y) := by
  simp only [isingYDensity, isingGibbsVec_mul_isingForwardDensity hJ]
  simp_rw [← Finset.mul_sum, Real.exp_add, ← Finset.mul_sum,
    sum_exp_inner_isingSpinVec (WithLp.toLp 2 h +
      Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y)]
  have hcosh_eq : Real.exp (∑ i : V, Real.log (Real.cosh (h i +
      Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y i))) =
      ∏ i : V, Real.cosh (h i +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y i) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ Real.exp_log (Real.cosh_pos _)
  rw [isingYPotential, neg_sub, sub_eq_add_neg, Real.exp_add, hcosh_eq]
  simp only [PiLp.add_apply]
  ring_nf

/-- Proposition 1(ii)(b): the marginal law $m_Y$ equals the exponential tilt
`volume.tilted (fun y ↦ -isingYPotential J h y)`. -/
theorem isingYMeasure_eq_tilted {J : Matrix V V ℝ} (hJ : J.PosSemidef) (h : V → ℝ) :
    isingYMeasure J h =
      (volume : Measure (EuclideanSpace ℝ V)).tilted (fun y ↦ -isingYPotential J h y) := by
  let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card V : ℝ) / 2) * (2 : ℝ) ^ Fintype.card V /
    isingPartition 1 J h
  have hc_pos : 0 < c := by
    have hpi_pos : 0 < (2 * Real.pi) ^ (-(Fintype.card V : ℝ) / 2) := by positivity
    have hZ_pos : 0 < isingPartition 1 J h := isingPartition_pos 1 J h
    positivity
  have hp_eq : ∀ y, isingYDensity J h y = c * Real.exp (-isingYPotential J h y) :=
    fun y ↦ isingYDensity_eq_exp_neg_isingYPotential hJ h y
  have hint_exp : ∫ y : EuclideanSpace ℝ V, Real.exp (-isingYPotential J h y) = c⁻¹ := by
    have hint_mul : c * ∫ y : EuclideanSpace ℝ V, Real.exp (-isingYPotential J h y) = 1 := by
      rw [← integral_const_mul]
      simp_rw [← hp_eq]
      exact integral_isingYDensity J h
    field_simp [hc_pos.ne']
    rw [mul_comm]
    exact hint_mul
  rw [isingYMeasure, Measure.tilted]
  congr 1; ext y
  rw [hp_eq y, hint_exp, div_inv_eq_mul, mul_comm]

/-- Closed-form Gibbs representation of conditional spin probabilities
$\mu_y(\sigma) = \exp\langle h + S y, x \rangle / \sum_\tau \exp\langle h + S y, x_\tau \rangle$.
-/
theorem isingCondProb_eq_exp_div_sum {J : Matrix V V ℝ} (hJ : J.PosSemidef) (h : V → ℝ)
    (y : EuclideanSpace ℝ V) (σ : V → Bool) :
    isingCondProb J h y σ =
      Real.exp ⟪WithLp.toLp 2 h + Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y,
          isingSpinVec σ⟫_ℝ /
        ∑ τ : V → Bool,
          Real.exp ⟪WithLp.toLp 2 h + Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y,
            isingSpinVec τ⟫_ℝ := by
  have hc_ne : ((2 * Real.pi) ^ (-(Fintype.card V : ℝ) / 2) / isingPartition 1 J h) *
      Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) ≠ 0 :=
    mul_ne_zero (div_ne_zero (by positivity) (isingPartition_pos 1 J h).ne') (Real.exp_ne_zero _)
  rw [isingCondProb, isingYDensity]
  simp_rw [isingGibbsVec_mul_isingForwardDensity hJ]
  have hnum : ((2 * Real.pi) ^ (-(Fintype.card V : ℝ) / 2) / isingPartition 1 J h) *
      Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2 +
        ⟪WithLp.toLp 2 h + Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y,
          isingSpinVec σ⟫_ℝ) =
      (((2 * Real.pi) ^ (-(Fintype.card V : ℝ) / 2) / isingPartition 1 J h) *
        Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2)) *
        Real.exp ⟪WithLp.toLp 2 h + Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y,
          isingSpinVec σ⟫_ℝ := by
    rw [Real.exp_add]; ring
  have hden : (∑ τ : V → Bool,
      ((2 * Real.pi) ^ (-(Fintype.card V : ℝ) / 2) / isingPartition 1 J h) *
        Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2 +
          ⟪WithLp.toLp 2 h + Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y,
            isingSpinVec τ⟫_ℝ)) =
      (((2 * Real.pi) ^ (-(Fintype.card V : ℝ) / 2) / isingPartition 1 J h) *
        Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2)) *
        ∑ τ : V → Bool, Real.exp ⟪WithLp.toLp 2 h +
          Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y, isingSpinVec τ⟫_ℝ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ ↦ by rw [Real.exp_add]; ring
  rw [hnum, hden, mul_div_mul_left _ _ hc_ne]

/-- Proposition 1(iii): $\mu_y$ factors as an explicit product distribution over coordinates
with external field $h + S y$. -/
theorem isingCondProb_eq_prod {J : Matrix V V ℝ} (hJ : J.PosSemidef) (h : V → ℝ)
    (y : EuclideanSpace ℝ V) (σ : V → Bool) :
    isingCondProb J h y σ =
      ∏ i : V,
        Real.exp ((h i + Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y i) *
            isingSpin (σ i)) /
          (2 * Real.cosh (h i + Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y i)) := by
  rw [isingCondProb_eq_exp_div_sum hJ]
  set u := WithLp.toLp 2 h + Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y
  rw [sum_exp_inner_isingSpinVec u]
  have hnum : Real.exp ⟪u, isingSpinVec σ⟫_ℝ = ∏ i : V, Real.exp (u i * isingSpin (σ i)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    simp only [isingSpinVec_apply, mul_comm (isingSpin _)]
    rw [Real.exp_sum]
  have hden : (2 : ℝ) ^ Fintype.card V * ∏ i : V, Real.cosh (u i) =
      ∏ i : V, (2 * Real.cosh (u i)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [hnum, hden, ← Finset.prod_div_distrib]
  rfl

private lemma det_toEuclideanCLM (A : Matrix V V ℝ) :
    LinearMap.det (Matrix.toEuclideanCLM (𝕜 := ℝ) A :
      EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V) = A.det := by
  let b := (EuclideanSpace.basisFun V ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  congr 1; ext i j
  rw [LinearMap.toMatrix_apply]
  change (Matrix.toEuclideanCLM (𝕜 := ℝ) A (EuclideanSpace.basisFun V ℝ j)).ofLp i = A i j
  simp [Matrix.toEuclideanCLM_apply, Matrix.mulVec, EuclideanSpace.single]

/-- Proposition 1(iv): when $J \succ 0$ is strictly positive definite, the linear change of
variables $y = S y'$ ($y' = S^{-1} y$) identifies the forward Gaussian density, backward restricted
Gaussian oracle
$\mu_{S y'}(x') \propto \mu(x') \exp(-\frac{1}{2}\langle x' - y', J(x' - y')\rangle)$,
and transition probabilities $P(x, x')$ with those of the classical $J^{-1}$-proximal sampler. -/
theorem isingProximal_posDef_changeOfVariables {J : Matrix V V ℝ} (hJ : J.PosDef)
    (h : V → ℝ) (σ σ' : V → Bool) :
    (∀ y' : EuclideanSpace ℝ V,
      isingForwardDensity J σ (Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y') =
        (2 * Real.pi) ^ (-(Fintype.card V : ℝ) / 2) *
          Real.exp (-(1 / 2 : ℝ) * ⟪y' - isingSpinVec σ,
            Matrix.toEuclideanCLM (𝕜 := ℝ) J (y' - isingSpinVec σ)⟫_ℝ)) ∧
    (∀ y' : EuclideanSpace ℝ V,
      isingCondProb J h (Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y') σ' =
        isingGibbsVec 1 J h σ' *
          Real.exp (-(1 / 2 : ℝ) * ⟪isingSpinVec σ' - y',
            Matrix.toEuclideanCLM (𝕜 := ℝ) J (isingSpinVec σ' - y')⟫_ℝ) /
          ∑ τ : V → Bool, isingGibbsVec 1 J h τ *
            Real.exp (-(1 / 2 : ℝ) * ⟪isingSpinVec τ - y',
              Matrix.toEuclideanCLM (𝕜 := ℝ) J (isingSpinVec τ - y')⟫_ℝ)) ∧
    isingProximalTransProb J h σ σ' =
      ∫ y' : EuclideanSpace ℝ V,
        Real.sqrt J.det * (2 * Real.pi) ^ (-(Fintype.card V : ℝ) / 2) *
          Real.exp (-(1 / 2 : ℝ) * ⟪y' - isingSpinVec σ,
            Matrix.toEuclideanCLM (𝕜 := ℝ) J (y' - isingSpinVec σ)⟫_ℝ) *
          isingCondProb J h (Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y') σ' := by
  set S := isingCouplingSqrt J
  set T : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanCLM (𝕜 := ℝ) S
  have hS_inj : Function.Injective T := by
    intro u v huv
    rw [← sub_eq_zero]
    have hnorm : ‖T (u - v)‖ ^ 2 = 0 := by
      rw [map_sub, huv, sub_self, norm_zero, sq, mul_zero]
    rw [norm_toEuclideanCLM_isingCouplingSqrt_sq hJ.posSemidef,
      inner_toEuclideanCLM_eq_dotProduct] at hnorm
    by_contra hne
    have hne' : (u - v).ofLp ≠ 0 := fun h0 ↦ hne (WithLp.ofLp_injective 2 h0)
    let w : V →₀ ℝ := Finsupp.equivFunOnFinite.symm (u - v).ofLp
    have hw_ne : w ≠ 0 := fun h0 ↦ hne' (by
      ext i
      simpa [w] using congrFun (congrArg (fun f : V →₀ ℝ ↦ (f : V → ℝ)) h0) i)
    have hpos_finsupp := hJ.2 hw_ne
    have hw_apply : ∀ i : V, w i = (u - v).ofLp i := fun _ ↦ rfl
    have hpos_dot : w.sum (fun i xi ↦ w.sum fun j xj ↦ star xi * J i j * xj) =
        (u - v).ofLp ⬝ᵥ J *ᵥ (u - v).ofLp := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      trans ∑ i : V, (u - v).ofLp i * ∑ j : V, J i j * (u - v).ofLp j
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), hw_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hw_apply, star_trivial]; ring
      · rfl
    linarith
  have hfwd : ∀ τ : V → Bool, ∀ y' : EuclideanSpace ℝ V,
      isingForwardDensity J τ (T y') =
        (2 * Real.pi) ^ (-(Fintype.card V : ℝ) / 2) *
          Real.exp (-(1 / 2 : ℝ) * ⟪y' - isingSpinVec τ,
            Matrix.toEuclideanCLM (𝕜 := ℝ) J (y' - isingSpinVec τ)⟫_ℝ) := fun τ y' ↦ by
    rw [isingForwardDensity_apply, ← map_sub,
      norm_toEuclideanCLM_isingCouplingSqrt_sq hJ.posSemidef (y' - isingSpinVec τ)]
    ring_nf
  refine ⟨hfwd σ, ?_, ?_⟩
  · intro y'
    have hsymm_norm : ∀ τ : V → Bool,
        ⟪y' - isingSpinVec τ, Matrix.toEuclideanCLM (𝕜 := ℝ) J (y' - isingSpinVec τ)⟫_ℝ =
          ⟪isingSpinVec τ - y',
            Matrix.toEuclideanCLM (𝕜 := ℝ) J (isingSpinVec τ - y')⟫_ℝ := fun τ ↦ by
      rw [← neg_sub (isingSpinVec τ) y', map_neg, inner_neg_left, inner_neg_right, neg_neg]
    have hc_ne : (2 * Real.pi) ^ (-(Fintype.card V : ℝ) / 2) ≠ 0 := by positivity
    rw [isingCondProb, isingYDensity]
    simp_rw [hfwd, hsymm_norm]
    have hnum : isingGibbsVec 1 J h σ' * ((2 * Real.pi) ^ (-(Fintype.card V : ℝ) / 2) *
          Real.exp (-(1 / 2 : ℝ) * ⟪isingSpinVec σ' - y',
            Matrix.toEuclideanCLM (𝕜 := ℝ) J (isingSpinVec σ' - y')⟫_ℝ)) =
        (2 * Real.pi) ^ (-(Fintype.card V : ℝ) / 2) *
          (isingGibbsVec 1 J h σ' * Real.exp (-(1 / 2 : ℝ) * ⟪isingSpinVec σ' - y',
            Matrix.toEuclideanCLM (𝕜 := ℝ) J (isingSpinVec σ' - y')⟫_ℝ)) := by ring
    have hden : (∑ τ : V → Bool, isingGibbsVec 1 J h τ *
          ((2 * Real.pi) ^ (-(Fintype.card V : ℝ) / 2) *
            Real.exp (-(1 / 2 : ℝ) * ⟪isingSpinVec τ - y',
              Matrix.toEuclideanCLM (𝕜 := ℝ) J (isingSpinVec τ - y')⟫_ℝ))) =
        (2 * Real.pi) ^ (-(Fintype.card V : ℝ) / 2) *
          ∑ τ : V → Bool, isingGibbsVec 1 J h τ * Real.exp (-(1 / 2 : ℝ) * ⟪isingSpinVec τ - y',
            Matrix.toEuclideanCLM (𝕜 := ℝ) J (isingSpinVec τ - y')⟫_ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ ↦ by ring
    rw [hnum, hden, mul_div_mul_left _ _ hc_ne]
  · have hT_bij : Function.Bijective T := ⟨hS_inj, LinearMap.injective_iff_surjective.mp hS_inj⟩
    have himage : T '' Set.univ = Set.univ := by rw [Set.image_univ, hT_bij.2.range_eq]
    have hdet : |(T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V).det| = Real.sqrt J.det := by
      have hsq : S.det ^ 2 = J.det := by
        rw [sq, ← Matrix.det_mul, isingCouplingSqrt_mul_self hJ.posSemidef]
      rw [det_toEuclideanCLM S, ← Real.sqrt_sq_eq_abs, hsq]
    have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      (μ := (volume : Measure (EuclideanSpace ℝ V))) MeasurableSet.univ
      (fun y' _ ↦ T.hasFDerivAt.hasFDerivWithinAt) hS_inj.injOn
      (fun y ↦ isingForwardDensity J σ y * isingCondProb J h y σ')
    rw [himage, setIntegral_univ, setIntegral_univ] at hchg
    rw [isingProximalTransProb, hchg]
    refine integral_congr_ae (.of_forall fun y' ↦ ?_)
    dsimp only
    rw [smul_eq_mul, hdet, hfwd σ y']
    ring

/-- Lemma 2(i): strict positivity $P(x, x') > 0$ for all $x, x' \in \Omega_V$. -/
theorem isingProximalTransProb_pos (J : Matrix V V ℝ) (h : V → ℝ) (σ σ' : V → Bool) :
    0 < isingProximalTransProb J h σ σ' := by
  have hnn : 0 ≤ᵐ[volume] fun y : EuclideanSpace ℝ V ↦
      isingForwardDensity J σ y * isingCondProb J h y σ' :=
    ae_of_all _ fun y ↦ mul_nonneg (isingForwardDensity_pos J σ y).le
      (isingCondProb_nonneg J h y σ')
  rw [isingProximalTransProb, integral_pos_iff_support_of_nonneg_ae hnn
    (integrable_isingForwardDensity_mul_isingCondProb J h σ σ')]
  have hsupp : Function.support (fun y : EuclideanSpace ℝ V ↦
      isingForwardDensity J σ y * isingCondProb J h y σ') = Set.univ := by
    ext y
    exact ⟨fun _ ↦ Set.mem_univ y, fun _ ↦
      (mul_pos (isingForwardDensity_pos J σ y) (isingCondProb_pos J h y σ')).ne'⟩
  rw [hsupp]
  exact (Metric.measure_ball_pos (volume : Measure (EuclideanSpace ℝ V)) 0 zero_lt_one).trans_le
    (measure_mono (Set.subset_univ _))

/-- Lemma 2(ii): stochastic normalization $\sum_{x'} P(x, x') = 1$ for every $x \in \Omega_V$. -/
theorem sum_isingProximalTransProb (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool) :
    ∑ σ' : V → Bool, isingProximalTransProb J h σ σ' = 1 := by
  simp only [isingProximalTransProb]
  rw [← integral_finsetSum Finset.univ
    fun σ' _ ↦ integrable_isingForwardDensity_mul_isingCondProb J h σ σ']
  simp_rw [← Finset.mul_sum, sum_isingCondProb, mul_one]
  exact integral_isingForwardDensity J σ

/-- Lemma 2(iii): pointwise detailed balance $\mu(x) P(x, x') = \mu(x') P(x', x)$ for all
$x, x' \in \Omega_V$. -/
theorem isingProximalTransProb_reversible (J : Matrix V V ℝ) (h : V → ℝ) (σ σ' : V → Bool) :
    isingGibbsVec 1 J h σ * isingProximalTransProb J h σ σ' =
      isingGibbsVec 1 J h σ' * isingProximalTransProb J h σ' σ := by
  have hsymm : ∀ a b : V → Bool,
      isingGibbsVec 1 J h a * isingProximalTransProb J h a b =
        ∫ y : EuclideanSpace ℝ V,
          isingYDensity J h y * isingCondProb J h y a * isingCondProb J h y b := fun a b ↦ by
    rw [isingProximalTransProb, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hpy : isingGibbsVec 1 J h a * isingForwardDensity J a y =
        isingYDensity J h y * isingCondProb J h y a := by
      rw [isingCondProb, mul_div_cancel₀ _ (isingYDensity_pos J h y).ne']
    dsimp only; rw [← mul_assoc, hpy]
  rw [hsymm σ σ', hsymm σ' σ]
  exact integral_congr_ae (.of_forall fun y ↦ by ring)

/-- Lemma 2(iv): kernel-level reversibility of `isingProximalKernel J h` with respect to
`isingGibbsMeasure 1 J h`. -/
theorem isingProximalKernel_reversible (J : Matrix V V ℝ) (h : V → ℝ) :
    (isingProximalKernel J h).IsReversible (isingGibbsMeasure 1 J h) := by
  classical
  intro A B hA hB
  have hint_eq : ∀ C D : Set (V → Bool), MeasurableSet C → MeasurableSet D →
      ∫⁻ x in C, isingProximalKernel J h x D ∂isingGibbsMeasure 1 J h =
        ∑ σ : V → Bool, ∑ σ' : V → Bool,
          if σ ∈ C ∧ σ' ∈ D then
            ENNReal.ofReal (isingGibbsVec 1 J h σ * isingProximalTransProb J h σ σ')
          else 0 := by
    intro C D hC hD
    rw [← lintegral_indicator hC, lintegral_fintype]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hσ : σ ∈ C
    · simp only [Set.indicator_of_mem hσ, hσ, true_and, isingGibbsMeasure_singleton,
        ← isingGibbsVec_def]
      have hD_meas : (isingProximalKernel J h σ) D =
          ∑ σ' : V → Bool, (if σ' ∈ D then 1 else 0) * isingProximalKernel J h σ {σ'} := by
        rw [← lintegral_indicator_one hD, lintegral_fintype]
        exact Finset.sum_congr rfl fun σ' _ ↦ by
          rw [Set.indicator_apply, Pi.one_apply, mul_comm]
      rw [hD_meas, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ' _ ↦ ?_
      by_cases hσ' : σ' ∈ D
      · simp only [hσ', ↓reduceIte, one_mul, isingProximalKernel_apply_singleton]
        rw [mul_comm, ← ENNReal.ofReal_mul (isingGibbsVec_nonneg 1 J h σ)]
      · simp [hσ']
    · simp [hσ]
  rw [hint_eq A B hA hB, hint_eq B A hB hA]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun σ' _ ↦ ?_
  by_cases hσ : σ ∈ A <;> by_cases hσ' : σ' ∈ B <;>
    simp [hσ, hσ', isingProximalTransProb_reversible]

/-- Lemma 2(v): pointwise stationarity $\sum_x \mu(x) P(x, x') = \mu(x')$. -/
theorem isingProximalTransProb_stationary (J : Matrix V V ℝ) (h : V → ℝ) (σ' : V → Bool) :
    ∑ σ : V → Bool, isingGibbsVec 1 J h σ * isingProximalTransProb J h σ σ' =
      isingGibbsVec 1 J h σ' := by
  simp_rw [isingProximalTransProb_reversible, ← Finset.mul_sum, sum_isingProximalTransProb, mul_one]

/-- Lemma 2(vi): kernel-level invariance `P ∘ₘ μ = μ`. -/
theorem isingProximalKernel_invariant (J : Matrix V V ℝ) (h : V → ℝ) :
    (isingProximalKernel J h).Invariant (isingGibbsMeasure 1 J h) :=
  (isingProximalKernel_reversible J h).invariant

/-- Lemma 2(vii): expectation invariance $\mathbb{E}_\mu[P f] = \mathbb{E}_\mu[f]$ for every
$f : \Omega_V \to \mathbb{R}$. -/
theorem integral_isingProximalOp_isingGibbsMeasure (J : Matrix V V ℝ) (h : V → ℝ)
    (f : (V → Bool) → ℝ) :
    ∫ σ : V → Bool, isingProximalOp J h f σ ∂isingGibbsMeasure 1 J h =
      ∫ σ : V → Bool, f σ ∂isingGibbsMeasure 1 J h := by
  have hint : ∀ g : (V → Bool) → ℝ,
      ∫ σ : V → Bool, g σ ∂isingGibbsMeasure 1 J h =
        ∑ σ : V → Bool, isingGibbsVec 1 J h σ * g σ := fun g ↦ by
    rw [integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      rw [smul_eq_mul, isingGibbsMeasure_real_singleton_eq_isingGibbsVec]
  rw [hint, hint]
  simp only [isingProximalOp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ' _ ↦ ?_
  simp_rw [← mul_assoc, ← Finset.sum_mul, isingProximalTransProb_stationary]

end IsingProximalDefs

/-! ### 2. Log-Concavity of the Auxiliary Marginal and Entropy Decomposition -/

section BakryEmeryAndEntropyDecomposition

variable {V : Type*} [Fintype V] [DecidableEq V]

private def coordSqrtCLM (J : Matrix V V ℝ) (i : V) : EuclideanSpace ℝ V →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J))

private lemma hasDerivAt_cosh (u : ℝ) : HasDerivAt Real.cosh (Real.sinh u) u := by
  have hfun : Real.cosh = fun x ↦ (Real.exp x + Real.exp (-x)) / 2 := funext Real.cosh_eq
  rw [hfun, Real.sinh_eq]
  have hneg : HasDerivAt (fun x ↦ Real.exp (-x)) (Real.exp (-u) * -1) u := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
  have hd : HasDerivAt (fun x ↦ (Real.exp x + Real.exp (-x)) / 2)
      ((Real.exp u + Real.exp (-u) * -1) / 2) u :=
    ((Real.hasDerivAt_exp u).fun_add hneg).div_const 2
  exact hd.congr_deriv (by ring)

private lemma hasDerivAt_sinh (u : ℝ) : HasDerivAt Real.sinh (Real.cosh u) u := by
  have hfun : Real.sinh = fun x ↦ (Real.exp x - Real.exp (-x)) / 2 := funext Real.sinh_eq
  rw [hfun, Real.cosh_eq]
  have hneg : HasDerivAt (fun x ↦ Real.exp (-x)) (Real.exp (-u) * -1) u := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
  have hd : HasDerivAt (fun x ↦ (Real.exp x - Real.exp (-x)) / 2)
      ((Real.exp u - Real.exp (-u) * -1) / 2) u :=
    ((Real.hasDerivAt_exp u).fun_sub hneg).div_const 2
  exact hd.congr_deriv (by ring)

private lemma one_le_cosh (u : ℝ) : 1 ≤ Real.cosh u := by
  nlinarith [Real.cosh_pos u, Real.cosh_sq_sub_sinh_sq u]

private lemma hasDerivAt_log_cosh (u : ℝ) :
    HasDerivAt (fun x ↦ Real.log (Real.cosh x)) (Real.tanh u) u := by
  have h := (hasDerivAt_cosh u).log (Real.cosh_pos u).ne'
  rwa [← Real.tanh_eq_sinh_div_cosh] at h

private lemma hasDerivAt_tanh (u : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh u)⁻¹ ^ 2) u := by
  have hfun : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  have hd := (hasDerivAt_sinh u).div (hasDerivAt_cosh u) (Real.cosh_pos u).ne'
  have hcos : Real.cosh u * Real.cosh u - Real.sinh u * Real.sinh u = 1 := by
    have := Real.cosh_sq_sub_sinh_sq u
    linarith [sq (Real.cosh u), sq (Real.sinh u)]
  rwa [hcos, one_div, ← inv_pow] at hd

/-- The marginal potential `isingYPotential J h` is `C^∞` on `EuclideanSpace ℝ V`. -/
theorem contDiff_isingYPotential (J : Matrix V V ℝ) (h : V → ℝ) :
    ContDiff ℝ ∞ (isingYPotential J h) := by
  have heq : isingYPotential J h = fun y : EuclideanSpace ℝ V ↦
      (1 / 2 : ℝ) * ⟪y, y⟫_ℝ - ∑ i : V, Real.log (Real.cosh (h i + coordSqrtCLM J i y)) := by
    ext y
    simp only [isingYPotential, real_inner_self_eq_norm_sq]
    rfl
  have hcosh : ContDiff ℝ ∞ Real.cosh := by
    rw [show Real.cosh = fun x ↦ (Real.exp x + Real.exp (-x)) / 2 from funext Real.cosh_eq]
    exact (Real.contDiff_exp.add (Real.contDiff_exp.comp contDiff_neg)).div_const 2
  rw [heq]
  have hid : ContDiff ℝ ∞ (id : EuclideanSpace ℝ V → EuclideanSpace ℝ V) := contDiff_id
  refine (contDiff_const.mul (hid.inner ℝ hid)).sub ?_
  refine ContDiff.sum fun i _ ↦ ContDiff.log ?_ fun y ↦ (Real.cosh_pos _).ne'
  exact hcosh.comp (contDiff_const.add (coordSqrtCLM J i).contDiff)

private lemma hasFDerivAt_isingYPotential (J : Matrix V V ℝ) (h : V → ℝ) (y : EuclideanSpace ℝ V) :
    HasFDerivAt (isingYPotential J h)
      (innerSL ℝ y - ∑ i : V, Real.tanh (h i + coordSqrtCLM J i y) • coordSqrtCLM J i) y := by
  unfold isingYPotential
  have hquad : HasFDerivAt (fun z : EuclideanSpace ℝ V ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (innerSL ℝ y) y := by
    have heq : (fun z : EuclideanSpace ℝ V ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) =
        fun z ↦ (1 / 2 : ℝ) * ⟪z, z⟫_ℝ := funext fun z ↦ by rw [real_inner_self_eq_norm_sq]
    rw [heq]
    refine (((hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq,
      innerSL_apply_apply, real_inner_comm, smul_eq_mul]
    ring
  refine hquad.sub (HasFDerivAt.fun_sum fun i _ ↦ ?_)
  have harg : HasFDerivAt (fun z : EuclideanSpace ℝ V ↦ h i + coordSqrtCLM J i z)
      (coordSqrtCLM J i) y := (coordSqrtCLM J i).hasFDerivAt.const_add (h i)
  convert (hasDerivAt_log_cosh (h i + coordSqrtCLM J i y)).comp_hasFDerivAt y harg using 1
  · rfl

private lemma fderiv_isingYPotential (J : Matrix V V ℝ) (h : V → ℝ) (y : EuclideanSpace ℝ V) :
    fderiv ℝ (isingYPotential J h) y =
      innerSL ℝ y - ∑ i : V, Real.tanh (h i + coordSqrtCLM J i y) • coordSqrtCLM J i :=
  (hasFDerivAt_isingYPotential J h y).fderiv

/-- Explicit diagonal second Fréchet derivative of `isingYPotential J h`. -/
theorem fderiv2_isingYPotential_eq (J : Matrix V V ℝ) (h : V → ℝ) (y v : EuclideanSpace ℝ V) :
    fderiv ℝ (fderiv ℝ (isingYPotential J h)) y v v =
      ‖v‖ ^ 2 - ∑ i : V, (Real.cosh (h i +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y i))⁻¹ ^ 2 *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) v i) ^ 2 := by
  let innerCLM : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V →L[ℝ] ℝ := innerSL ℝ
  have hf_eq : fderiv ℝ (isingYPotential J h) =
      fun z ↦ innerCLM z - ∑ i : V, Real.tanh (h i + coordSqrtCLM J i z) • coordSqrtCLM J i :=
    funext (fderiv_isingYPotential J h)
  have hd_inner : HasFDerivAt (fun z ↦ innerCLM z) innerCLM y := innerCLM.hasFDerivAt
  have hd_term : ∀ i : V, HasFDerivAt
      (fun z ↦ Real.tanh (h i + coordSqrtCLM J i z) • coordSqrtCLM J i)
      (((Real.cosh (h i + coordSqrtCLM J i y))⁻¹ ^ 2 • coordSqrtCLM J i).smulRight
        (coordSqrtCLM J i)) y := fun i ↦ by
    have harg : HasFDerivAt (fun z : EuclideanSpace ℝ V ↦ h i + coordSqrtCLM J i z)
        (coordSqrtCLM J i) y := (coordSqrtCLM J i).hasFDerivAt.const_add (h i)
    exact ((hasDerivAt_tanh (h i + coordSqrtCLM J i y)).comp_hasFDerivAt y harg).smul_const
      (coordSqrtCLM J i)
  have hd_sub : HasFDerivAt
      (fun z ↦ innerCLM z - ∑ i : V, Real.tanh (h i + coordSqrtCLM J i z) • coordSqrtCLM J i)
      (innerCLM - ∑ i : V, ((Real.cosh (h i + coordSqrtCLM J i y))⁻¹ ^ 2 •
        coordSqrtCLM J i).smulRight (coordSqrtCLM J i)) y :=
    hd_inner.sub (HasFDerivAt.fun_sum fun i _ ↦ hd_term i)
  rw [hf_eq, hd_sub.fderiv]
  simp only [innerCLM, sub_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, coordSqrtCLM,
    ContinuousLinearMap.comp_apply]
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [show ∀ z : EuclideanSpace ℝ V, (EuclideanSpace.proj i) z = z.ofLp i from fun _ ↦ rfl]
  ring

/-- Lemma 3(i): Hessian lower bound $D^2 U(y)(v, v) \ge \delta \|v\|_2^2$ whenever
$0 \preceq J \preceq (1 - \delta) I_V$. -/
theorem fderiv2_isingYPotential_ge {J : Matrix V V ℝ} (hJ : J.PosSemidef) {δ : ℝ}
    (hJ_ub : J ≤ (1 - δ) • (1 : Matrix V V ℝ)) (h : V → ℝ) (y v : EuclideanSpace ℝ V) :
    δ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (isingYPotential J h)) y v v := by
  rw [fderiv2_isingYPotential_eq]
  have hsum_le : ∑ i : V, (Real.cosh (h i +
      Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y i))⁻¹ ^ 2 *
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) v i) ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hinv_nn : 0 ≤ (Real.cosh (h i +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y i))⁻¹ :=
      inv_nonneg.mpr (Real.cosh_pos _).le
    have hinv_le : (Real.cosh (h i +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y i))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_cosh _)
    have hsq_le : (Real.cosh (h i +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y i))⁻¹ ^ 2 ≤ 1 := by nlinarith
    simpa [Real.norm_eq_abs, sq_abs] using mul_le_of_le_one_left (sq_nonneg _) hsq_le
  linarith [norm_toEuclideanCLM_isingCouplingSqrt_sq_le hJ hJ_ub v]

/-- Lemma 3(ii): $U$ is $\delta$-strongly convex on $\mathbb{R}^V$. -/
theorem strongConvexOn_isingYPotential {J : Matrix V V ℝ} (hJ : J.PosSemidef) {δ : ℝ}
    (hJ_ub : J ≤ (1 - δ) • (1 : Matrix V V ℝ)) (h : V → ℝ) :
    StrongConvexOn Set.univ δ (isingYPotential J h) :=
  Measure.strongConvexOn_univ_of_fderiv2_ge ((contDiff_isingYPotential J h).of_le (by simp))
    fun y v ↦ fderiv2_isingYPotential_ge hJ hJ_ub h y v

/-- Lemma 3(iii): Bakry–Émery logarithmic Sobolev inequality $\mathrm{LSI}(1/\delta)$ for
`isingYMeasure J h`. -/
theorem logSobolevInequality_isingYMeasure {J : Matrix V V ℝ} (hJ : J.PosSemidef) {δ : ℝ}
    (hδ : 0 < δ) (hJ_ub : J ≤ (1 - δ) • (1 : Matrix V V ℝ)) (h : V → ℝ) :
    (isingYMeasure J h).LogSobolevInequality (1 / δ) := by
  rw [isingYMeasure_eq_tilted hJ h]
  exact Measure.logSobolevInequality_tilted_of_fderiv2_ge
    ((contDiff_isingYPotential J h).of_le (by simp)) hδ
    fun y v ↦ fderiv2_isingYPotential_ge hJ hJ_ub h y v

/-- Lemma 3(iv): application of Bakry–Émery $\mathrm{LSI}(1/\delta)$ to any bounded smooth
test function $\psi \in C^\infty(\mathbb{R}^V, \mathbb{R})$ with uniformly bounded gradient. -/
theorem entropy_sq_le_isingYMeasure_of_bdd {J : Matrix V V ℝ} (hJ : J.PosSemidef) {δ : ℝ}
    (hδ : 0 < δ) (hJ_ub : J ≤ (1 - δ) • (1 : Matrix V V ℝ)) (h : V → ℝ)
    {ψ : EuclideanSpace ℝ V → ℝ} (hψ_c : ContDiff ℝ ∞ ψ) {M L : ℝ}
    (hM : ∀ y, |ψ y| ≤ M) (hL : ∀ y, ‖fderiv ℝ ψ y‖ ≤ L) :
    (isingYMeasure J h).entropy (fun y ↦ ψ y ^ 2) ≤
      (2 / δ) * ∫ y : EuclideanSpace ℝ V, ‖fderiv ℝ ψ y‖ ^ 2 ∂isingYMeasure J h := by
  have hlsi := logSobolevInequality_isingYMeasure hJ hδ hJ_ub h
  have hsq_le : ∀ y, |ψ y ^ 2| ≤ M ^ 2 := fun y ↦ by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM y) 2
  have hmemLp : MemLp (fun y ↦ ‖fderiv ℝ ψ y‖) 2 (isingYMeasure J h) := by
    refine MemLp.of_bound ((hψ_c.continuous_fderiv (by simp)).norm).aestronglyMeasurable
      L (.of_forall fun y ↦ ?_)
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hL y
  have hint_sq : Integrable (fun y ↦ ψ y ^ 2) (isingYMeasure J h) :=
    (integrable_const (M ^ 2)).mono' (hψ_c.continuous.pow 2).aestronglyMeasurable
      (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hsq_le y)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M ^ 2)).bddAbove_image
    Real.continuous_mul_log.abs.continuousOn
  have hint_log : Integrable (fun y ↦ ψ y ^ 2 * Real.log (ψ y ^ 2)) (isingYMeasure J h) := by
    refine (integrable_const K).mono'
      (Real.continuous_mul_log.comp (by fun_prop : Continuous fun y ↦ ψ y ^ 2)).aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    refine hK ⟨ψ y ^ 2, ⟨sq_nonneg _, ?_⟩, rfl⟩
    simpa [abs_of_nonneg (sq_nonneg (ψ y))] using hsq_le y
  have hres := hlsi.apply ψ hψ_c hmemLp hint_sq hint_log
  simpa [mul_assoc, div_eq_mul_inv, one_mul] using hres

/-- Conditional expectation $g(y) = \mathbb{E}_{\mu_y}[f] = \sum_\sigma \mu_y(\sigma) f(\sigma)$.
-/
@[expose] def isingCondExpect (J : Matrix V V ℝ) (h : V → ℝ) (f : (V → Bool) → ℝ)
    (y : EuclideanSpace ℝ V) : ℝ :=
  ∑ σ : V → Bool, isingCondProb J h y σ * f σ

/-- Definitional unfolding of `isingCondExpect`. -/
theorem isingCondExpect_def (J : Matrix V V ℝ) (h : V → ℝ) (f : (V → Bool) → ℝ)
    (y : EuclideanSpace ℝ V) :
    isingCondExpect J h f y = ∑ σ : V → Bool, isingCondProb J h y σ * f σ := rfl

/-- Conditional expectation `isingCondExpect J h f y` equals the integral against
`isingCondMeasure J h y`. -/
theorem isingCondExpect_eq_integral (J : Matrix V V ℝ) (h : V → ℝ) (f : (V → Bool) → ℝ)
    (y : EuclideanSpace ℝ V) :
    isingCondExpect J h f y = ∫ σ : V → Bool, f σ ∂isingCondMeasure J h y :=
  (integral_isingCondMeasure J h y f).symm

/-- Nonnegativity of `isingCondExpect` for nonnegative `f`. -/
theorem isingCondExpect_nonneg (J : Matrix V V ℝ) (h : V → ℝ) {f : (V → Bool) → ℝ}
    (hf : ∀ σ, 0 ≤ f σ) (y : EuclideanSpace ℝ V) : 0 ≤ isingCondExpect J h f y :=
  Finset.sum_nonneg fun σ _ ↦ mul_nonneg (isingCondProb_nonneg J h y σ) (hf σ)

/-- Pointwise upper bound on `isingCondExpect` by any uniform upper bound on `f`. -/
theorem isingCondExpect_le_of_le (J : Matrix V V ℝ) (h : V → ℝ) {f : (V → Bool) → ℝ} {M : ℝ}
    (hM : ∀ σ, f σ ≤ M) (y : EuclideanSpace ℝ V) : isingCondExpect J h f y ≤ M := by
  calc
    isingCondExpect J h f y
      ≤ ∑ σ : V → Bool, isingCondProb J h y σ * M :=
        Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (hM σ) (isingCondProb_nonneg J h y σ)
    _ = M := by rw [← Finset.sum_mul, sum_isingCondProb, one_mul]

/-- Smoothness (`C^∞`) of `y ↦ isingCondProb J h y σ`. -/
theorem contDiff_isingCondProb {J : Matrix V V ℝ} (hJ : J.PosSemidef) (h : V → ℝ)
    (σ : V → Bool) : ContDiff ℝ ∞ (fun y ↦ isingCondProb J h y σ) := by
  have heq : (fun y ↦ isingCondProb J h y σ) =
      fun y ↦ Real.exp ⟪WithLp.toLp 2 h +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y, isingSpinVec σ⟫_ℝ /
        ∑ τ : V → Bool, Real.exp ⟪WithLp.toLp 2 h +
          Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y, isingSpinVec τ⟫_ℝ :=
    funext fun y ↦ isingCondProb_eq_exp_div_sum hJ h y σ
  rw [heq]
  have hlin : ∀ τ : V → Bool, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ V ↦
      Real.exp ⟪WithLp.toLp 2 h +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y, isingSpinVec τ⟫_ℝ := fun τ ↦
    Real.contDiff_exp.comp
      ((contDiff_const.add (Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J)).contDiff).inner
        ℝ contDiff_const)
  exact (hlin σ).div (ContDiff.sum fun τ _ ↦ hlin τ) fun y ↦
    (Finset.sum_pos (fun τ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

/-- Lemma 4(i)(a): smoothness (`C^∞`) of `isingCondExpect J h f`. -/
theorem contDiff_isingCondExpect {J : Matrix V V ℝ} (hJ : J.PosSemidef) (h : V → ℝ)
    (f : (V → Bool) → ℝ) : ContDiff ℝ ∞ (isingCondExpect J h f) :=
  ContDiff.sum fun σ _ ↦ (contDiff_isingCondProb hJ h σ).mul contDiff_const

private lemma continuous_isingCondExpect (J : Matrix V V ℝ) (h : V → ℝ) (f : (V → Bool) → ℝ) :
    Continuous (isingCondExpect J h f) := by
  unfold isingCondExpect
  fun_prop

private lemma abs_isingCondExpect_le (J : Matrix V V ℝ) (h : V → ℝ) (f : (V → Bool) → ℝ)
    (y : EuclideanSpace ℝ V) : |isingCondExpect J h f y| ≤ ∑ σ : V → Bool, |f σ| := by
  calc
    |isingCondExpect J h f y|
      ≤ ∑ σ : V → Bool, |isingCondProb J h y σ * f σ| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : V → Bool, isingCondProb J h y σ * |f σ| := Finset.sum_congr rfl fun σ _ ↦ by
        rw [abs_mul, abs_of_nonneg (isingCondProb_nonneg J h y σ)]
    _ ≤ ∑ σ : V → Bool, 1 * |f σ| := Finset.sum_le_sum fun σ _ ↦
        mul_le_mul_of_nonneg_right (isingCondProb_le_one J h y σ) (abs_nonneg _)
    _ = ∑ σ : V → Bool, |f σ| := by simp

private lemma integral_isingYMeasure_eq_integral_density (J : Matrix V V ℝ) (h : V → ℝ)
    (φ : EuclideanSpace ℝ V → ℝ) :
    ∫ y : EuclideanSpace ℝ V, φ y ∂isingYMeasure J h =
      ∫ y : EuclideanSpace ℝ V, isingYDensity J h y * φ y := by
  have hm : Measurable fun y : EuclideanSpace ℝ V ↦ ENNReal.ofReal (isingYDensity J h y) :=
    ENNReal.measurable_ofReal.comp (continuous_isingYDensity J h).measurable
  rw [isingYMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (isingYDensity_pos J h y).le, smul_eq_mul]

/-- Lemma 4(i)(b): expectation identity $\mathbb{E}_{m_Y}[g] = \mathbb{E}_\mu[f]$. -/
theorem integral_isingCondExpect_isingYMeasure (J : Matrix V V ℝ) (h : V → ℝ)
    (f : (V → Bool) → ℝ) :
    ∫ y : EuclideanSpace ℝ V, isingCondExpect J h f y ∂isingYMeasure J h =
      ∫ σ : V → Bool, f σ ∂isingGibbsMeasure 1 J h := by
  rw [integral_isingYMeasure_eq_integral_density]
  have hpt : (fun y : EuclideanSpace ℝ V ↦ isingYDensity J h y * isingCondExpect J h f y) =
      fun y ↦ ∑ σ : V → Bool, (isingGibbsVec 1 J h σ * f σ) * isingForwardDensity J σ y := by
    ext y
    rw [isingCondExpect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hpy : isingYDensity J h y * isingCondProb J h y σ =
        isingGibbsVec 1 J h σ * isingForwardDensity J σ y := by
      rw [isingCondProb, mul_div_cancel₀ _ (isingYDensity_pos J h y).ne']
    calc
      isingYDensity J h y * (isingCondProb J h y σ * f σ)
        = (isingYDensity J h y * isingCondProb J h y σ) * f σ := by ring
      _ = (isingGibbsVec 1 J h σ * f σ) * isingForwardDensity J σ y := by rw [hpy]; ring
  rw [hpt,
    integral_finsetSum Finset.univ fun σ _ ↦ (integrable_isingForwardDensity J σ).const_mul _]
  simp only [integral_const_mul, integral_isingForwardDensity, mul_one]
  rw [integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun σ _ ↦ by
    rw [smul_eq_mul, isingGibbsMeasure_real_singleton_eq_isingGibbsVec]

private lemma integrable_isingCondExpect_isingYMeasure (J : Matrix V V ℝ) (h : V → ℝ)
    (g : (V → Bool) → ℝ) : Integrable (isingCondExpect J h g) (isingYMeasure J h) :=
  (integrable_const _).mono' (continuous_isingCondExpect J h g).aestronglyMeasurable
    (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using abs_isingCondExpect_le J h g y)

private lemma integrable_isingCondExpect_mul_log (J : Matrix V V ℝ) (h : V → ℝ)
    {f : (V → Bool) → ℝ} (hf : ∀ σ, 0 ≤ f σ) :
    Integrable (fun y ↦ isingCondExpect J h f y * Real.log (isingCondExpect J h f y))
      (isingYMeasure J h) := by
  let M : ℝ := ∑ σ : V → Bool, f σ
  have hle : ∀ y, isingCondExpect J h f y ≤ M := fun y ↦ isingCondExpect_le_of_le J h
    (fun σ ↦ Finset.single_le_sum (fun τ _ ↦ hf τ) (Finset.mem_univ σ)) y
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).bddAbove_image
    Real.continuous_mul_log.abs.continuousOn
  refine (integrable_const K).mono'
    (Real.continuous_mul_log.comp (continuous_isingCondExpect J h f)).aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hK ⟨isingCondExpect J h f y, ⟨isingCondExpect_nonneg J h hf y, hle y⟩, rfl⟩

/-- Lemma 4(i)(c): $m_Y$-integrability of the conditional entropy
`y ↦ (isingCondMeasure J h y).entropy f`. -/
theorem integrable_entropy_isingCondMeasure (J : Matrix V V ℝ) (h : V → ℝ)
    {f : (V → Bool) → ℝ} (hf : ∀ σ, 0 ≤ f σ) :
    Integrable (fun y ↦ (isingCondMeasure J h y).entropy f) (isingYMeasure J h) := by
  have heq : (fun y ↦ (isingCondMeasure J h y).entropy f) =
      fun y ↦ isingCondExpect J h (fun σ ↦ f σ * Real.log (f σ)) y -
        isingCondExpect J h f y * Real.log (isingCondExpect J h f y) := by
    ext y
    rw [Measure.entropy_def, integral_isingCondMeasure, integral_isingCondMeasure]; rfl
  rw [heq]
  exact (integrable_isingCondExpect_isingYMeasure J h _).sub
    (integrable_isingCondExpect_mul_log J h hf)

/-- Lemma 4(ii): law of total entropy
$\mathrm{Ent}_\mu(f) = \int \mathrm{Ent}_{\mu_y}(f)\,\mathrm{d}m_Y(y) + \mathrm{Ent}_{m_Y}(g)$. -/
theorem entropy_isingGibbsMeasure_eq_add (J : Matrix V V ℝ) (h : V → ℝ)
    {f : (V → Bool) → ℝ} (hf : ∀ σ, 0 ≤ f σ) :
    (isingGibbsMeasure 1 J h).entropy f =
      (∫ y : EuclideanSpace ℝ V, (isingCondMeasure J h y).entropy f ∂isingYMeasure J h) +
        (isingYMeasure J h).entropy (isingCondExpect J h f) := by
  have heq : ∀ y, (isingCondMeasure J h y).entropy f =
      isingCondExpect J h (fun σ ↦ f σ * Real.log (f σ)) y -
        isingCondExpect J h f y * Real.log (isingCondExpect J h f y) := fun y ↦ by
    rw [Measure.entropy_def, integral_isingCondMeasure, integral_isingCondMeasure]; rfl
  simp_rw [heq]
  rw [integral_sub (integrable_isingCondExpect_isingYMeasure J h _)
      (integrable_isingCondExpect_mul_log J h hf),
    integral_isingCondExpect_isingYMeasure J h (fun σ ↦ f σ * Real.log (f σ)),
    Measure.entropy_def, Measure.entropy_def, integral_isingCondExpect_isingYMeasure J h f]
  ring

/-- Conditional-expectation representation of the proximal Markov operator:
$(P f)(x) = \int g(y) \, F(x, \mathrm{d}y)$. -/
theorem isingProximalOp_eq_integral (J : Matrix V V ℝ) (h : V → ℝ) (f : (V → Bool) → ℝ)
    (σ : V → Bool) :
    isingProximalOp J h f σ =
      ∫ y : EuclideanSpace ℝ V, isingCondExpect J h f y ∂(isingForwardKernel J σ) := by
  have hf_int : ∀ σ' : V → Bool, Integrable (fun y : EuclideanSpace ℝ V ↦
      isingForwardDensity J σ y * (isingCondProb J h y σ' * f σ')) := fun σ' ↦ by
    have heq : (fun y : EuclideanSpace ℝ V ↦
        isingForwardDensity J σ y * (isingCondProb J h y σ' * f σ')) =
        fun y ↦ f σ' * (isingForwardDensity J σ y * isingCondProb J h y σ') := by
      ext y; ring
    rw [heq]
    exact (integrable_isingForwardDensity_mul_isingCondProb J h σ σ').const_mul _
  have hsum_eq : isingProximalOp J h f σ =
      ∫ y : EuclideanSpace ℝ V, isingForwardDensity J σ y * isingCondExpect J h f y := by
    simp only [isingProximalOp, isingProximalTransProb, ← integral_mul_const, isingCondExpect,
      Finset.mul_sum]
    simp_rw [mul_assoc]
    rw [← integral_finsetSum Finset.univ fun σ' _ ↦ hf_int σ']
  rw [hsum_eq, isingForwardKernel_apply, isotropicGaussianMeasure_def]
  change _ = ∫ y : EuclideanSpace ℝ V, isingCondExpect J h f y
    ∂volume.withDensity (ENNReal.ofReal ∘ isingForwardDensity J σ)
  rw [integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp (continuous_isingForwardDensity J σ).measurable)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal (isingForwardDensity_pos J σ y).le, smul_eq_mul]

/-- Lemma 4(iii): backward data-processing inequality
$\mathrm{Ent}_\mu(P f) \le \mathrm{Ent}_{m_Y}(g)$. -/
theorem entropy_isingProximalOp_le (J : Matrix V V ℝ) (h : V → ℝ)
    {f : (V → Bool) → ℝ} (hf : ∀ σ, 0 ≤ f σ) :
    (isingGibbsMeasure 1 J h).entropy (isingProximalOp J h f) ≤
      (isingYMeasure J h).entropy (isingCondExpect J h f) := by
  let g := isingCondExpect J h f
  let M : ℝ := ∑ σ : V → Bool, f σ
  have hg_cont : Continuous g := continuous_isingCondExpect J h f
  have hg_le : ∀ y, g y ≤ M := fun y ↦ isingCondExpect_le_of_le J h
    (fun σ ↦ Finset.single_le_sum (fun τ _ ↦ hf τ) (Finset.mem_univ σ)) y
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).bddAbove_image
    Real.continuous_mul_log.abs.continuousOn
  have hjensen : ∀ σ : V → Bool,
      isingProximalOp J h f σ * Real.log (isingProximalOp J h f σ) ≤
        ∫ y : EuclideanSpace ℝ V, isingForwardDensity J σ y * (g y * Real.log (g y)) := fun σ ↦ by
    rw [isingProximalOp_eq_integral J h f σ]
    have hg_int : Integrable g (isingForwardKernel J σ) :=
      (integrable_const M).mono' hg_cont.aestronglyMeasurable
        (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (isingCondExpect_nonneg J h hf y)]
          exact hg_le y)
    have hglog_int : Integrable (fun y ↦ g y * Real.log (g y)) (isingForwardKernel J σ) :=
      (integrable_const K).mono' (Real.continuous_mul_log.comp hg_cont).aestronglyMeasurable
        (.of_forall fun y ↦ hK ⟨g y, ⟨isingCondExpect_nonneg J h hf y, hg_le y⟩, rfl⟩)
    have hcvx := Real.convexOn_mul_log.map_integral_le Real.continuous_mul_log.continuousOn
      isClosed_Ici (.of_forall fun y ↦ isingCondExpect_nonneg J h hf y) hg_int hglog_int
    refine hcvx.trans_eq ?_
    rw [isingForwardKernel_apply, isotropicGaussianMeasure_def]
    change (∫ y : EuclideanSpace ℝ V, g y * Real.log (g y)
        ∂volume.withDensity (ENNReal.ofReal ∘ isingForwardDensity J σ)) = _
    rw [integral_withDensity_eq_integral_toReal_smul
      (ENNReal.measurable_ofReal.comp (continuous_isingForwardDensity J σ).measurable)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [ENNReal.toReal_ofReal (isingForwardDensity_pos J σ y).le, smul_eq_mul]
  have hint_dens : ∀ σ : V → Bool, Integrable (fun y : EuclideanSpace ℝ V ↦
      isingGibbsVec 1 J h σ * (isingForwardDensity J σ y * (g y * Real.log (g y)))) := fun σ ↦ by
    refine (((integrable_isingForwardDensity J σ).const_mul K).const_mul
      (isingGibbsVec 1 J h σ)).mono' ?_ (.of_forall fun y ↦ ?_)
    · exact (continuous_const.mul ((continuous_isingForwardDensity J σ).mul
        (Real.continuous_mul_log.comp hg_cont))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (isingGibbsVec_pos 1 J h σ),
        abs_of_pos (isingForwardDensity_pos J σ y)]
      refine mul_le_mul_of_nonneg_left ?_ (isingGibbsVec_pos 1 J h σ).le
      calc
        isingForwardDensity J σ y * |g y * Real.log (g y)|
          ≤ isingForwardDensity J σ y * K :=
            mul_le_mul_of_nonneg_left (hK ⟨g y, ⟨isingCondExpect_nonneg J h hf y, hg_le y⟩, rfl⟩)
              (isingForwardDensity_pos J σ y).le
        _ = K * isingForwardDensity J σ y := mul_comm _ _
  have hsum_bd : (∑ σ : V → Bool, isingGibbsVec 1 J h σ *
      (isingProximalOp J h f σ * Real.log (isingProximalOp J h f σ))) ≤
      ∫ y : EuclideanSpace ℝ V, isingYDensity J h y * (g y * Real.log (g y)) := by
    calc
      ∑ σ : V → Bool, isingGibbsVec 1 J h σ *
          (isingProximalOp J h f σ * Real.log (isingProximalOp J h f σ))
        ≤ ∑ σ : V → Bool, isingGibbsVec 1 J h σ *
            ∫ y : EuclideanSpace ℝ V, isingForwardDensity J σ y * (g y * Real.log (g y)) :=
          Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (hjensen σ)
            (isingGibbsVec_nonneg 1 J h σ)
      _ = ∑ σ : V → Bool, ∫ y : EuclideanSpace ℝ V,
            isingGibbsVec 1 J h σ * (isingForwardDensity J σ y * (g y * Real.log (g y))) :=
          Finset.sum_congr rfl fun σ _ ↦ (integral_const_mul _ _).symm
      _ = ∫ y : EuclideanSpace ℝ V, ∑ σ : V → Bool,
            isingGibbsVec 1 J h σ * (isingForwardDensity J σ y * (g y * Real.log (g y))) :=
          (integral_finsetSum Finset.univ fun σ _ ↦ hint_dens σ).symm
      _ = ∫ y : EuclideanSpace ℝ V, isingYDensity J h y * (g y * Real.log (g y)) := by
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          simp only [isingYDensity, Finset.sum_mul, mul_assoc]
  rw [Measure.entropy_def, Measure.entropy_def, integral_isingYMeasure_eq_integral_density]
  have hPf_int : ∫ σ : V → Bool, isingProximalOp J h f σ * Real.log (isingProximalOp J h f σ)
      ∂isingGibbsMeasure 1 J h =
      ∑ σ : V → Bool, isingGibbsVec 1 J h σ *
        (isingProximalOp J h f σ * Real.log (isingProximalOp J h f σ)) := by
    rw [integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      rw [smul_eq_mul, isingGibbsMeasure_real_singleton_eq_isingGibbsVec]
  rw [hPf_int, integral_isingProximalOp_isingGibbsMeasure,
    ← integral_isingCondExpect_isingYMeasure J h f]
  exact sub_le_sub_right hsum_bd _

end BakryEmeryAndEntropyDecomposition

end PaperLib.Probability.MarkovChain
