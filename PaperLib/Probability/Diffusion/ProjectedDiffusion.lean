module

public import PaperLib.Probability.Diffusion.Generator
public import Mathlib.Probability.Kernel.Disintegration.Integral
public import TauCeti.Analysis.Matrix.Normed

import PaperLib.Probability.HypoellipticDiffusion.FokkerPlanckAdjoint
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Projected Diffusion Generators, Marginal Invariance, and Block Fokker–Planck Adjoints

This module develops conditional-kernel projections of diffusion coefficients, split-coordinate
slow/fast generators and marginal infinitesimal invariance via measure disintegration, block
formal $L^2$ Fokker–Planck adjoint operators and kernel-splitting criteria, the Gibbs free-energy
logarithmic coordinate derivative identity, and separating `[Nontrivial]` Gaussian witnesses:

1. **Conditional kernel projection of coefficients** (`projectedDrift`, `projectedCovar`):
   averaging drift and diffusion-matrix coefficients against a Markov kernel $\kappa$, transferring
   uniform norm bounds, matrix symmetry, uniform ellipticity $\zeta \|v\|_2^2 \le v^\top A v$, and
   positive semidefiniteness.
2. **Split-coordinate generators and marginal invariance** (`slowDiffusionGenerator`,
   `fastDiffusionGenerator`): product-space slow and fast multivariate generators, annihilation of
   $h \circ \mathrm{fst}$ by `fastDiffusionGenerator`, exact disintegration against
   $\rho = \rho_{\mathrm{fst}} \otimes_{\mathrm{m}} \rho_{\mathrm{cond}}$, and marginal
   infinitesimal invariance `integral_projectedGenerator_eq_zero_of_invariant`.
3. **Block formal $L^2$ Fokker–Planck adjoints** (`fpAdjointX`, `fpAdjointXY`, `fpAdjointSliceY`,
   `fpAdjointY`, `fpAdjointFull`): vanishing of the vertical integral of `fpAdjointY`,
   product-density factorization `fpAdjointY_mul`, and the kernel-splitting equivalence
   `fpAdjointFull_eq_zero_and_eq_frozen_iff`.
4. **Gibbs free-energy logarithmic derivative** (`coordPartial_log_integral_exp_neg`):
   differentiation under the integral sign for
   $\partial_i \log \int \exp(-V(x, y))\,\mathrm{d}\mu(y)$.
5. **Nontrivial two-coordinate Gaussian witnesses** on `(Fin 1 → ℝ) × (Fin 1 → ℝ)`:
   separable Gaussian stationary witness where both `fpAdjointX` and `fpAdjointY` vanish, and a
   coupled-drift negative witness where `fpAdjointY ≠ 0`.

## Main declarations

* `ProbabilityTheory.projectedDrift`, `ProbabilityTheory.norm_projectedDrift_le_of_norm_le`:
  conditional kernel drift projection and uniform bound transfer.
* `ProbabilityTheory.projectedCovar`, `ProbabilityTheory.isSymm_projectedCovar`,
  `ProbabilityTheory.dotProduct_projectedCovar_ge`, `ProbabilityTheory.posSemidef_projectedCovar`:
  conditional kernel covariance projection, symmetry, uniform ellipticity, and positive
  semidefiniteness preservation.
* `ProbabilityTheory.slowDiffusionGenerator`, `ProbabilityTheory.fastDiffusionGenerator`,
  `ProbabilityTheory.fastDiffusionGenerator_comp_fst`,
  `ProbabilityTheory.integral_projectedGenerator_eq_integral_slow`,
  `ProbabilityTheory.integral_projectedGenerator_eq_zero_of_invariant`: split-coordinate generators,
  disintegration identity, and marginal infinitesimal invariance.
* `ProbabilityTheory.fpAdjointX`, `ProbabilityTheory.fpAdjointXY`,
  `ProbabilityTheory.fpAdjointSliceY`, `ProbabilityTheory.fpAdjointY`,
  `ProbabilityTheory.fpAdjointFull`, `ProbabilityTheory.integral_fpAdjointY_eq_zero`,
  `ProbabilityTheory.fpAdjointY_mul`, `ProbabilityTheory.fpAdjointFull_eq_zero_and_eq_frozen_iff`:
  block Fokker–Planck adjoint operators, vertical flux vanishing, product factorization, and
  kernel-splitting equivalence.
* `ProbabilityTheory.coordPartial_log_integral_exp_neg`: free-energy / Gibbs logarithmic
  coordinate derivative identity.
* `ProbabilityTheory.separableGaussianPotential`, `ProbabilityTheory.fpAdjointX_separableGaussian`,
  `ProbabilityTheory.fpAdjointY_separableGaussian`, `ProbabilityTheory.fpAdjointY_coupled_ne_zero`:
  nontrivial separable and coupled Gaussian witnesses on `(Fin 1 → ℝ) × (Fin 1 → ℝ)`.
-/

@[expose] public section

namespace Matrix

/-- $L^\infty$-operator `ContinuousENorm` aligned with `Matrix`'s default product topology. -/
@[instance_reducible]
noncomputable def linftyOpContinuousENorm {m n E : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup E] : ContinuousENorm (Matrix m n E) :=
  @ESeminormedAddMonoid.toContinuousENorm (Matrix m n E)
    Matrix.linftyOpSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
    (@SeminormedAddGroup.toESeminormedAddMonoid (Matrix m n E)
      Matrix.linftyOpSeminormedAddCommGroup.toSeminormedAddGroup)

namespace Norms.Operator
attribute [scoped instance] Matrix.linftyOpContinuousENorm
end Norms.Operator

end Matrix

open MeasureTheory Set Filter
open scoped Topology

namespace ProbabilityTheory

section ConditionalProjection

open scoped Matrix Matrix.Norms.Operator

section DriftProjection

variable {E F G : Type*} [MeasurableSpace E] [MeasurableSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Conditional kernel projection of a drift field $f : E \times F \to G$ against a kernel
$\kappa : \mathrm{Kernel}\,E\,F$, defined pointwise by
$(\bar{f}_\kappa)(x) = \int_F f(x, y)\,\kappa(x, \mathrm{d}y)$. -/
noncomputable def projectedDrift (κ : Kernel E F) (f : E × F → G) (x : E) : G :=
  ∫ y, f (x, y) ∂(κ x)

/-- Definitional function equality for `ProbabilityTheory.projectedDrift`. -/
lemma projectedDrift_def (κ : Kernel E F) (f : E × F → G) :
    projectedDrift κ f = fun x ↦ ∫ y, f (x, y) ∂(κ x) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.projectedDrift`. -/
@[grind =] lemma projectedDrift_apply (κ : Kernel E F) (f : E × F → G) (x : E) :
    projectedDrift κ f x = ∫ y, f (x, y) ∂(κ x) := rfl

/-- `ProbabilityTheory.projectedDrift` maps the zero drift field to zero. -/
@[simp] lemma projectedDrift_zero (κ : Kernel E F) (x : E) :
    projectedDrift κ (0 : E × F → G) x = 0 := by
  simp [projectedDrift_apply]

/-- For a Markov kernel $\kappa$, `ProbabilityTheory.projectedDrift` preserves constant drift
fields. -/
@[simp] lemma projectedDrift_const [CompleteSpace G] (κ : Kernel E F) [IsMarkovKernel κ]
    (c : G) (x : E) : projectedDrift κ (fun _ ↦ c) x = c := by
  simp [projectedDrift_apply]

/-- Uniform norm-bound transfer under a Markov kernel: if $\|f(x, y)\| \le C$ for all $y \in F$,
then $\|\bar{f}_\kappa(x)\| \le C$. -/
theorem norm_projectedDrift_le_of_norm_le (κ : Kernel E F) [IsMarkovKernel κ]
    (f : E × F → G) (x : E) {C : ℝ} (hbdd : ∀ y, ‖f (x, y)‖ ≤ C) :
    ‖projectedDrift κ f x‖ ≤ C := by
  rw [projectedDrift_apply]
  exact (norm_integral_le_of_norm_le_const (μ := κ x) (C := C)
    (ae_of_all _ hbdd)).trans_eq (by simp)

end DriftProjection

section CovarProjection

variable {E F ι : Type*} [MeasurableSpace E] [MeasurableSpace F] [Fintype ι]

private noncomputable def matrixEntryCLM (i j : ι) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun A ↦ by rw [one_mul]; exact Matrix.norm_apply_le_linfty_opNorm A i j

@[simp]
private lemma matrixEntryCLM_apply (i j : ι) (A : Matrix ι ι ℝ) : matrixEntryCLM i j A = A i j :=
  rfl

/-- Conditional kernel projection of a diffusion matrix field
$a : E \times F \to \mathrm{Matrix}\,\iota\,\iota\,\mathbb{R}$ against a kernel
$\kappa : \mathrm{Kernel}\,E\,F$, defined pointwise by
$(\bar{a}_\kappa)(x) = \int_F a(x, y)\,\kappa(x, \mathrm{d}y)$ under the $L^\infty$ operator
matrix norm. -/
noncomputable def projectedCovar (κ : Kernel E F) (a : E × F → Matrix ι ι ℝ) (x : E) :
    Matrix ι ι ℝ :=
  ∫ y, a (x, y) ∂(κ x)

/-- Definitional function equality for `ProbabilityTheory.projectedCovar`. -/
lemma projectedCovar_def (κ : Kernel E F) (a : E × F → Matrix ι ι ℝ) :
    projectedCovar κ a = fun x ↦ ∫ y, a (x, y) ∂(κ x) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.projectedCovar`. -/
@[grind =] lemma projectedCovar_apply (κ : Kernel E F) (a : E × F → Matrix ι ι ℝ) (x : E) :
    projectedCovar κ a x = ∫ y, a (x, y) ∂(κ x) := rfl

/-- `ProbabilityTheory.projectedCovar` maps the zero matrix field to zero. -/
@[simp] lemma projectedCovar_zero (κ : Kernel E F) (x : E) :
    projectedCovar κ (0 : E × F → Matrix ι ι ℝ) x = 0 := by
  simp [projectedCovar_apply]

/-- For a Markov kernel $\kappa$, `ProbabilityTheory.projectedCovar` preserves constant matrix
fields. -/
@[simp] lemma projectedCovar_const (κ : Kernel E F) [IsMarkovKernel κ]
    (M : Matrix ι ι ℝ) (x : E) : projectedCovar κ (fun _ ↦ M) x = M := by
  simp [projectedCovar_apply]

/-- Characterization of matrix-valued Bochner integrability via entrywise real integrability. -/
lemma integrable_matrix_iff_entrywise {μ : Measure F} {M : F → Matrix ι ι ℝ} :
    Integrable M μ ↔ ∀ i j, Integrable (fun y ↦ M y i j) μ := by
  classical
  constructor
  · intro hM i j
    exact (matrixEntryCLM i j).integrable_comp hM
  · intro hM
    have hsum : Integrable (fun y ↦ ∑ i : ι, ∑ j : ι,
        M y i j • Matrix.of (fun a b ↦ if a = i ∧ b = j then (1 : ℝ) else 0)) μ :=
      integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hM i j).smul_const _
    refine hsum.congr (ae_of_all _ fun y ↦ ?_)
    ext a b
    simp [Matrix.sum_apply, ite_and]

/-- Entrywise evaluation of `ProbabilityTheory.projectedCovar` when $y \mapsto a(x, y)$ is
$\kappa(x)$-integrable. -/
lemma projectedCovar_entry (κ : Kernel E F) {a : E × F → Matrix ι ι ℝ} {x : E}
    (ha : Integrable (fun y ↦ a (x, y)) (κ x)) (i j : ι) :
    projectedCovar κ a x i j = ∫ y, a (x, y) i j ∂(κ x) := by
  change matrixEntryCLM i j (projectedCovar κ a x) = ∫ y, matrixEntryCLM i j (a (x, y)) ∂(κ x)
  rw [projectedCovar_apply]
  exact ((matrixEntryCLM i j).integral_comp_comm ha).symm

/-- Symmetry preservation: if $a(x, y)$ is symmetric for every $y \in F$, then the projected
covariance matrix `projectedCovar κ a x` is symmetric. -/
theorem isSymm_projectedCovar (κ : Kernel E F) {a : E × F → Matrix ι ι ℝ} {x : E}
    (hsymm : ∀ y, (a (x, y)).IsSymm) : (projectedCovar κ a x).IsSymm := by
  by_cases ha : Integrable (fun y ↦ a (x, y)) (κ x)
  · ext i j
    simp only [Matrix.transpose_apply, projectedCovar_entry κ ha]
    exact integral_congr_ae (ae_of_all _ fun y ↦ (hsymm y).apply i j)
  · rw [projectedCovar_apply, integral_undef ha]
    exact Matrix.isSymm_zero

/-- Uniform ellipticity preservation: under a Markov kernel $\kappa$, if $y \mapsto a(x, y)$ is
$\kappa(x)$-integrable and $\zeta (v \cdot v) \le v \cdot (a(x, y) v)$ for all $y \in F$, then
$\zeta (v \cdot v) \le v \cdot ((\bar{a}_\kappa)(x) v)$. -/
theorem dotProduct_projectedCovar_ge (κ : Kernel E F) [IsMarkovKernel κ]
    {a : E × F → Matrix ι ι ℝ} {x : E} (ha : Integrable (fun y ↦ a (x, y)) (κ x))
    {ζ : ℝ} {v : ι → ℝ} (hell : ∀ y, ζ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (a (x, y)) *ᵥ v) :
    ζ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (projectedCovar κ a x) *ᵥ v := by
  let qForm : Matrix ι ι ℝ →L[ℝ] ℝ :=
    ∑ i : ι, ∑ j : ι, (v i * v j) • matrixEntryCLM i j
  have hqForm : ∀ M : Matrix ι ι ℝ, qForm M = v ⬝ᵥ M *ᵥ v := fun M ↦ by
    simp only [qForm, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, matrixEntryCLM_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hcomm : qForm (projectedCovar κ a x) = ∫ y, qForm (a (x, y)) ∂(κ x) := by
    rw [projectedCovar_apply]
    exact (qForm.integral_comp_comm ha).symm
  rw [← hqForm (projectedCovar κ a x), hcomm]
  have hconst : ζ * (v ⬝ᵥ v) = ∫ _ : F, ζ * (v ⬝ᵥ v) ∂(κ x) := by simp
  rw [hconst]
  refine integral_mono (integrable_const _) (qForm.integrable_comp ha) fun y ↦ ?_
  rw [hqForm]
  exact hell y

/-- Positive-semidefiniteness preservation: under a Markov kernel $\kappa$, if $y \mapsto a(x, y)$
is $\kappa(x)$-integrable and $a(x, y)$ is positive semidefinite for all $y \in F$, then
`projectedCovar κ a x` is positive semidefinite. -/
theorem posSemidef_projectedCovar (κ : Kernel E F) [IsMarkovKernel κ]
    {a : E × F → Matrix ι ι ℝ} {x : E} (ha : Integrable (fun y ↦ a (x, y)) (κ x))
    (hpsd : ∀ y, (a (x, y)).PosSemidef) : (projectedCovar κ a x).PosSemidef := by
  refine (Matrix.posSemidef_iff_dotProduct_mulVec).mpr ⟨?_, fun v ↦ ?_⟩
  · exact isSymm_projectedCovar κ fun y ↦ (hpsd y).isHermitian
  · simpa using dotProduct_projectedCovar_ge κ ha (ζ := 0) (v := v) fun y ↦ by
      simpa using (hpsd y).dotProduct_mulVec_nonneg v

end CovarProjection

end ConditionalProjection

section SplitGeneratorsAndDisintegration

open scoped Matrix Matrix.Norms.Operator

section SlowGenerator

variable {ι F : Type*} [Fintype ι] [DecidableEq ι]

/-- Slow-coordinate second-order diffusion generator on a product state space
$(\iota \to \mathbb{R}) \times F$: evaluates `multivariateDiffusionGenerator` in the first
coordinate with the second coordinate $y = p_2$ held frozen. -/
noncomputable def slowDiffusionGenerator (f : (ι → ℝ) × F → ι → ℝ)
    (a : (ι → ℝ) × F → Matrix ι ι ℝ) (φ : (ι → ℝ) × F → ℝ) (p : (ι → ℝ) × F) : ℝ :=
  multivariateDiffusionGenerator (fun x ↦ f (x, p.2)) (fun x ↦ a (x, p.2))
    (fun x ↦ φ (x, p.2)) p.1

/-- Definitional function equality for `ProbabilityTheory.slowDiffusionGenerator`. -/
lemma slowDiffusionGenerator_def (f : (ι → ℝ) × F → ι → ℝ)
    (a : (ι → ℝ) × F → Matrix ι ι ℝ) (φ : (ι → ℝ) × F → ℝ) :
    slowDiffusionGenerator f a φ = fun p ↦
      multivariateDiffusionGenerator (fun x ↦ f (x, p.2)) (fun x ↦ a (x, p.2))
        (fun x ↦ φ (x, p.2)) p.1 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.slowDiffusionGenerator`. -/
@[grind =] lemma slowDiffusionGenerator_apply (f : (ι → ℝ) × F → ι → ℝ)
    (a : (ι → ℝ) × F → Matrix ι ι ℝ) (φ : (ι → ℝ) × F → ℝ) (p : (ι → ℝ) × F) :
    slowDiffusionGenerator f a φ p =
      multivariateDiffusionGenerator (fun x ↦ f (x, p.2)) (fun x ↦ a (x, p.2))
        (fun x ↦ φ (x, p.2)) p.1 := rfl

/-- Evaluation of `ProbabilityTheory.slowDiffusionGenerator` on a purely slow observable
$h \circ \mathrm{fst}$. -/
lemma slowDiffusionGenerator_comp_fst (f : (ι → ℝ) × F → ι → ℝ)
    (a : (ι → ℝ) × F → Matrix ι ι ℝ) (h : (ι → ℝ) → ℝ) (p : (ι → ℝ) × F) :
    slowDiffusionGenerator f a (h ∘ Prod.fst) p =
      multivariateDiffusionGenerator (fun x ↦ f (x, p.2)) (fun x ↦ a (x, p.2)) h p.1 := rfl

end SlowGenerator

section FastGenerator

variable {E κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Fast-coordinate second-order diffusion generator on a product state space
$E \times (\kappa \to \mathbb{R})$: evaluates `multivariateDiffusionGenerator` in the second
coordinate with the first coordinate $x = p_1$ held frozen. -/
noncomputable def fastDiffusionGenerator (g : E × (κ → ℝ) → κ → ℝ)
    (b : E × (κ → ℝ) → Matrix κ κ ℝ) (φ : E × (κ → ℝ) → ℝ) (p : E × (κ → ℝ)) : ℝ :=
  multivariateDiffusionGenerator (fun y ↦ g (p.1, y)) (fun y ↦ b (p.1, y))
    (fun y ↦ φ (p.1, y)) p.2

/-- Definitional function equality for `ProbabilityTheory.fastDiffusionGenerator`. -/
lemma fastDiffusionGenerator_def (g : E × (κ → ℝ) → κ → ℝ)
    (b : E × (κ → ℝ) → Matrix κ κ ℝ) (φ : E × (κ → ℝ) → ℝ) :
    fastDiffusionGenerator g b φ = fun p ↦
      multivariateDiffusionGenerator (fun y ↦ g (p.1, y)) (fun y ↦ b (p.1, y))
        (fun y ↦ φ (p.1, y)) p.2 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.fastDiffusionGenerator`. -/
@[grind =] lemma fastDiffusionGenerator_apply (g : E × (κ → ℝ) → κ → ℝ)
    (b : E × (κ → ℝ) → Matrix κ κ ℝ) (φ : E × (κ → ℝ) → ℝ) (p : E × (κ → ℝ)) :
    fastDiffusionGenerator g b φ p =
      multivariateDiffusionGenerator (fun y ↦ g (p.1, y)) (fun y ↦ b (p.1, y))
        (fun y ↦ φ (p.1, y)) p.2 := rfl

/-- Every observable depending only on the slow coordinate (`h ∘ Prod.fst`) is annihilated
pointwise by `ProbabilityTheory.fastDiffusionGenerator`. -/
@[simp] theorem fastDiffusionGenerator_comp_fst (g : E × (κ → ℝ) → κ → ℝ)
    (b : E × (κ → ℝ) → Matrix κ κ ℝ) (h : E → ℝ) (p : E × (κ → ℝ)) :
    fastDiffusionGenerator g b (h ∘ Prod.fst) p = 0 := by
  rw [fastDiffusionGenerator_apply]
  change multivariateDiffusionGenerator (fun y ↦ g (p.1, y)) (fun y ↦ b (p.1, y))
    (fun _ ↦ h p.1) p.2 = 0
  rw [multivariateDiffusionGenerator_const, Pi.zero_apply]

end FastGenerator

section DisintegrationInvariance

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace F]
  [StandardBorelSpace F] [Nonempty F]

omit [StandardBorelSpace F] [Nonempty F] in
private lemma integrable_slowDiffusionGenerator_comp_fst
    {ρ : Measure ((ι → ℝ) × F)}
    {f : (ι → ℝ) × F → ι → ℝ} {a : (ι → ℝ) × F → Matrix ι ι ℝ} {h : (ι → ℝ) → ℝ}
    (hf_der : ∀ i, Integrable (fun p ↦ f p i * coordPartial i h p.1) ρ)
    (ha_der : ∀ i j, Integrable (fun p ↦ a p i j * coordPartial i (coordPartial j h) p.1) ρ) :
    Integrable (fun p ↦ slowDiffusionGenerator f a (h ∘ Prod.fst) p) ρ := by
  have h1 : Integrable (fun p ↦ ∑ i, f p i * coordPartial i h p.1) ρ :=
    integrable_finsetSum _ fun i _ ↦ hf_der i
  have h2 : Integrable
      (fun p ↦ (1 / 2 : ℝ) * ∑ i, ∑ j, a p i j * coordPartial i (coordPartial j h) p.1) ρ :=
    (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ha_der i j).const_mul _
  exact (h1.add h2).congr (ae_of_all _ fun p ↦ by
    simp only [Pi.add_apply, slowDiffusionGenerator_comp_fst,
      multivariateDiffusionGenerator_apply])

/-- **Disintegration identity for projected diffusion generators**: for any finite measure
$\rho$ on $(\iota \to \mathbb{R}) \times F$ (in particular, any probability measure), integrating
the projected slow generator against the marginal $\rho_{\mathrm{fst}}$ coincides with
integrating `slowDiffusionGenerator f a (h ∘ Prod.fst)` against $\rho$. -/
theorem integral_projectedGenerator_eq_integral_slow
    (ρ : Measure ((ι → ℝ) × F)) [IsFiniteMeasure ρ]
    {f : (ι → ℝ) × F → ι → ℝ} {a : (ι → ℝ) × F → Matrix ι ι ℝ} {h : (ι → ℝ) → ℝ}
    (hf : Integrable f ρ) (ha : Integrable a ρ)
    (hf_der : ∀ i, Integrable (fun p ↦ f p i * coordPartial i h p.1) ρ)
    (ha_der : ∀ i j, Integrable (fun p ↦ a p i j * coordPartial i (coordPartial j h) p.1) ρ) :
    ∫ x, multivariateDiffusionGenerator (projectedDrift ρ.condKernel f)
        (projectedCovar ρ.condKernel a) h x ∂ρ.fst =
      ∫ p, slowDiffusionGenerator f a (h ∘ Prod.fst) p ∂ρ := by
  have hslow_int := integrable_slowDiffusionGenerator_comp_fst hf_der ha_der
  rw [← Measure.integral_condKernel hslow_int]
  refine integral_congr_ae ?_
  have hae_f := hf.condKernel_ae
  have hae_a := ha.condKernel_ae
  have hae_fd : ∀ᵐ x ∂ρ.fst,
      ∀ i, Integrable (fun y ↦ f (x, y) i * coordPartial i h x) (ρ.condKernel x) :=
    ae_all_iff.mpr fun i ↦ (hf_der i).condKernel_ae
  have hae_ad : ∀ᵐ x ∂ρ.fst,
      ∀ i j, Integrable (fun y ↦ a (x, y) i j * coordPartial i (coordPartial j h) x)
        (ρ.condKernel x) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ (ha_der i j).condKernel_ae
  filter_upwards [hae_f, hae_a, hae_fd, hae_ad] with x hfx hax hfdx hadx
  have hdrift : ∀ i : ι, projectedDrift ρ.condKernel f x i * coordPartial i h x =
      ∫ y, f (x, y) i * coordPartial i h x ∂(ρ.condKernel x) := fun i ↦ by
    let proj_i : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i
    have hproj : projectedDrift ρ.condKernel f x i = ∫ y, f (x, y) i ∂(ρ.condKernel x) := by
      change proj_i (projectedDrift ρ.condKernel f x) = ∫ y, proj_i (f (x, y)) ∂(ρ.condKernel x)
      rw [projectedDrift_apply, proj_i.integral_comp_comm hfx]
    rw [hproj, ← integral_mul_const]
  have hcov : ∀ i j : ι, projectedCovar ρ.condKernel a x i j *
        coordPartial i (coordPartial j h) x =
      ∫ y, a (x, y) i j * coordPartial i (coordPartial j h) x ∂(ρ.condKernel x) := fun i j ↦ by
    rw [projectedCovar_entry ρ.condKernel hax i j, ← integral_mul_const]
  have hsum1 : ∑ i : ι, (∫ y, f (x, y) i * coordPartial i h x ∂(ρ.condKernel x)) =
      ∫ y, ∑ i : ι, f (x, y) i * coordPartial i h x ∂(ρ.condKernel x) :=
    (integral_finsetSum _ fun i _ ↦ hfdx i).symm
  have hsum2 : ∑ i : ι, ∑ j : ι,
        (∫ y, a (x, y) i j * coordPartial i (coordPartial j h) x ∂(ρ.condKernel x)) =
      ∫ y, ∑ i : ι, ∑ j : ι, a (x, y) i j * coordPartial i (coordPartial j h) x
        ∂(ρ.condKernel x) := by
    have hinner : ∀ i : ι,
        ∑ j : ι, (∫ y, a (x, y) i j * coordPartial i (coordPartial j h) x ∂(ρ.condKernel x)) =
          ∫ y, ∑ j : ι, a (x, y) i j * coordPartial i (coordPartial j h) x ∂(ρ.condKernel x) :=
      fun i ↦ (integral_finsetSum _ fun j _ ↦ hadx i j).symm
    simp_rw [hinner]
    exact (integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hadx i j).symm
  have hint1 : Integrable (fun y ↦ ∑ i : ι, f (x, y) i * coordPartial i h x) (ρ.condKernel x) :=
    integrable_finsetSum _ fun i _ ↦ hfdx i
  have hint2 : Integrable
      (fun y ↦ (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
        a (x, y) i j * coordPartial i (coordPartial j h) x) (ρ.condKernel x) :=
    (integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hadx i j).const_mul _
  rw [multivariateDiffusionGenerator_apply]
  simp_rw [hdrift, hcov, hsum1, hsum2, ← integral_const_mul (1 / 2 : ℝ), ← integral_add hint1 hint2]
  rfl

end DisintegrationInvariance

section MarginalInvariance

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Marginal infinitesimal invariance**: if $\rho$ is infinitesimally invariant for the split
generator $L_{\mathrm{slow}} + L_{\mathrm{fast}}$ on purely slow observables $h \circ \mathrm{fst}$,
then the marginal $\rho_{\mathrm{fst}}$ is infinitesimally invariant for the projected generator
with coefficients $(\bar{f}_{\rho_{\mathrm{cond}}}, \bar{a}_{\rho_{\mathrm{cond}}})$. -/
theorem integral_projectedGenerator_eq_zero_of_invariant
    (ρ : Measure ((ι → ℝ) × (κ → ℝ))) [IsFiniteMeasure ρ]
    {f : (ι → ℝ) × (κ → ℝ) → ι → ℝ} {a : (ι → ℝ) × (κ → ℝ) → Matrix ι ι ℝ}
    (g : (ι → ℝ) × (κ → ℝ) → κ → ℝ) (b : (ι → ℝ) × (κ → ℝ) → Matrix κ κ ℝ)
    {h : (ι → ℝ) → ℝ}
    (hf : Integrable f ρ) (ha : Integrable a ρ)
    (hf_der : ∀ i, Integrable (fun p ↦ f p i * coordPartial i h p.1) ρ)
    (ha_der : ∀ i j, Integrable (fun p ↦ a p i j * coordPartial i (coordPartial j h) p.1) ρ)
    (hinv : ∫ p, (slowDiffusionGenerator f a (h ∘ Prod.fst) p +
      fastDiffusionGenerator g b (h ∘ Prod.fst) p) ∂ρ = 0) :
    ∫ x, multivariateDiffusionGenerator (projectedDrift ρ.condKernel f)
        (projectedCovar ρ.condKernel a) h x ∂ρ.fst = 0 := by
  rw [integral_projectedGenerator_eq_integral_slow ρ hf ha hf_der ha_der]
  simpa only [fastDiffusionGenerator_comp_fst, add_zero] using hinv

end MarginalInvariance

end SplitGeneratorsAndDisintegration

section BlockFokkerPlanckAdjoint

section BlockOperators

section BlockX

variable {ι F : Type*} [Fintype ι] [DecidableEq ι]

/-- Slow-block formal $L^2$ Fokker–Planck adjoint operator $\mathcal{L}_x^*$ on
$(\iota \to \mathbb{R}) \times F$:
$(\mathcal{L}_x^* \nu)(x, y) = -\sum_i \partial_{x_i}(f_i(\cdot, y)\nu(\cdot, y))(x) +
\frac{1}{2}\sum_{i, j} \partial_{x_j}\partial_{x_i}((A_{11})_{ij}(\cdot, y)\nu(\cdot, y))(x)$. -/
noncomputable def fpAdjointX (f : (ι → ℝ) × F → ι → ℝ)
    (A₁₁ : (ι → ℝ) × F → Matrix ι ι ℝ) (ν : (ι → ℝ) × F → ℝ) (p : (ι → ℝ) × F) : ℝ :=
  -∑ i : ι, coordPartial i (fun x' ↦ f (x', p.2) i * ν (x', p.2)) p.1 +
    (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
      coordPartial j (fun x' ↦ coordPartial i (fun x'' ↦ A₁₁ (x'', p.2) i j * ν (x'', p.2)) x') p.1

/-- Definitional function equality for `ProbabilityTheory.fpAdjointX`. -/
lemma fpAdjointX_def (f : (ι → ℝ) × F → ι → ℝ) (A₁₁ : (ι → ℝ) × F → Matrix ι ι ℝ)
    (ν : (ι → ℝ) × F → ℝ) :
    fpAdjointX f A₁₁ ν = fun p ↦
      -∑ i : ι, coordPartial i (fun x' ↦ f (x', p.2) i * ν (x', p.2)) p.1 +
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
          coordPartial j (fun x' ↦ coordPartial i
            (fun x'' ↦ A₁₁ (x'', p.2) i j * ν (x'', p.2)) x') p.1 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.fpAdjointX`. -/
@[grind =] lemma fpAdjointX_apply (f : (ι → ℝ) × F → ι → ℝ) (A₁₁ : (ι → ℝ) × F → Matrix ι ι ℝ)
    (ν : (ι → ℝ) × F → ℝ) (p : (ι → ℝ) × F) :
    fpAdjointX f A₁₁ ν p =
      -∑ i : ι, coordPartial i (fun x' ↦ f (x', p.2) i * ν (x', p.2)) p.1 +
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
          coordPartial j (fun x' ↦ coordPartial i
            (fun x'' ↦ A₁₁ (x'', p.2) i j * ν (x'', p.2)) x') p.1 := rfl

end BlockX

section BlockXY

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Cross-covariance formal $L^2$ Fokker–Planck adjoint operator $\mathcal{L}_{xy}^*$ on
$(\iota \to \mathbb{R}) \times (\kappa \to \mathbb{R})$:
$(\mathcal{L}_{xy}^* \nu)(x, y) = \frac{1}{2}\sum_{i, k}
\partial_{y_k}\partial_{x_i}((A_{12})_{ik}\nu)(x, y) +
\frac{1}{2}\sum_{k, i} \partial_{x_i}\partial_{y_k}((A_{21})_{ki}\nu)(x, y)$. -/
noncomputable def fpAdjointXY (A₁₂ : (ι → ℝ) × (κ → ℝ) → Matrix ι κ ℝ)
    (A₂₁ : (ι → ℝ) × (κ → ℝ) → Matrix κ ι ℝ) (ν : (ι → ℝ) × (κ → ℝ) → ℝ)
    (p : (ι → ℝ) × (κ → ℝ)) : ℝ :=
  (1 / 2 : ℝ) *
    (∑ i : ι, ∑ k : κ,
      coordPartial k (fun y' ↦ coordPartial i (fun x' ↦ A₁₂ (x', y') i k * ν (x', y')) p.1) p.2 +
     ∑ k : κ, ∑ i : ι,
      coordPartial i (fun x' ↦ coordPartial k (fun y' ↦ A₂₁ (x', y') k i * ν (x', y')) p.2) p.1)

/-- Definitional function equality for `ProbabilityTheory.fpAdjointXY`. -/
lemma fpAdjointXY_def (A₁₂ : (ι → ℝ) × (κ → ℝ) → Matrix ι κ ℝ)
    (A₂₁ : (ι → ℝ) × (κ → ℝ) → Matrix κ ι ℝ) (ν : (ι → ℝ) × (κ → ℝ) → ℝ) :
    fpAdjointXY A₁₂ A₂₁ ν = fun p ↦ (1 / 2 : ℝ) *
      (∑ i : ι, ∑ k : κ,
        coordPartial k (fun y' ↦ coordPartial i
          (fun x' ↦ A₁₂ (x', y') i k * ν (x', y')) p.1) p.2 +
       ∑ k : κ, ∑ i : ι,
        coordPartial i (fun x' ↦ coordPartial k
          (fun y' ↦ A₂₁ (x', y') k i * ν (x', y')) p.2) p.1) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.fpAdjointXY`. -/
@[grind =] lemma fpAdjointXY_apply (A₁₂ : (ι → ℝ) × (κ → ℝ) → Matrix ι κ ℝ)
    (A₂₁ : (ι → ℝ) × (κ → ℝ) → Matrix κ ι ℝ) (ν : (ι → ℝ) × (κ → ℝ) → ℝ)
    (p : (ι → ℝ) × (κ → ℝ)) :
    fpAdjointXY A₁₂ A₂₁ ν p = (1 / 2 : ℝ) *
      (∑ i : ι, ∑ k : κ,
        coordPartial k (fun y' ↦ coordPartial i
          (fun x' ↦ A₁₂ (x', y') i k * ν (x', y')) p.1) p.2 +
       ∑ k : κ, ∑ i : ι,
        coordPartial i (fun x' ↦ coordPartial k
          (fun y' ↦ A₂₁ (x', y') k i * ν (x', y')) p.2) p.1) := rfl

end BlockXY

section BlockY

variable {E κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Frozen-slow-coordinate formal $L^2$ Fokker–Planck adjoint operator $\mathcal{L}_{y; x}^*$
acting on $y$-densities $q : (\kappa \to \mathbb{R}) \to \mathbb{R}$ at fixed slow state $x \in E$:
$(\mathcal{L}_{y; x}^* q)(y) = -\sum_k \partial_{y_k}(g_k(x, \cdot) q)(y) +
\frac{1}{2}\sum_{k, l} \partial_{y_l}\partial_{y_k}((A_{22})_{kl}(x, \cdot) q)(y)$. -/
noncomputable def fpAdjointSliceY (g : E × (κ → ℝ) → κ → ℝ)
    (A₂₂ : E × (κ → ℝ) → Matrix κ κ ℝ) (x : E) (q : (κ → ℝ) → ℝ) (y : κ → ℝ) : ℝ :=
  -∑ k : κ, coordPartial k (fun y' ↦ g (x, y') k * q y') y +
    (1 / 2 : ℝ) * ∑ k : κ, ∑ l : κ,
      coordPartial l (fun y' ↦ coordPartial k (fun y'' ↦ A₂₂ (x, y'') k l * q y'') y') y

/-- Definitional function equality for `ProbabilityTheory.fpAdjointSliceY`. -/
lemma fpAdjointSliceY_def (g : E × (κ → ℝ) → κ → ℝ) (A₂₂ : E × (κ → ℝ) → Matrix κ κ ℝ)
    (x : E) (q : (κ → ℝ) → ℝ) :
    fpAdjointSliceY g A₂₂ x q = fun y ↦
      -∑ k : κ, coordPartial k (fun y' ↦ g (x, y') k * q y') y +
        (1 / 2 : ℝ) * ∑ k : κ, ∑ l : κ,
          coordPartial l (fun y' ↦ coordPartial k
            (fun y'' ↦ A₂₂ (x, y'') k l * q y'') y') y := rfl

/-- Pointwise evaluation of `ProbabilityTheory.fpAdjointSliceY`. -/
@[grind =] lemma fpAdjointSliceY_apply (g : E × (κ → ℝ) → κ → ℝ)
    (A₂₂ : E × (κ → ℝ) → Matrix κ κ ℝ) (x : E) (q : (κ → ℝ) → ℝ) (y : κ → ℝ) :
    fpAdjointSliceY g A₂₂ x q y =
      -∑ k : κ, coordPartial k (fun y' ↦ g (x, y') k * q y') y +
        (1 / 2 : ℝ) * ∑ k : κ, ∑ l : κ,
          coordPartial l (fun y' ↦ coordPartial k
            (fun y'' ↦ A₂₂ (x, y'') k l * q y'') y') y := rfl

/-- Fast-block formal $L^2$ Fokker–Planck adjoint operator $\mathcal{L}_y^*$ on
$E \times (\kappa \to \mathbb{R})$, defined by applying `fpAdjointSliceY` along the $y$-slice at
fixed $x = p_1$. -/
noncomputable def fpAdjointY (g : E × (κ → ℝ) → κ → ℝ)
    (A₂₂ : E × (κ → ℝ) → Matrix κ κ ℝ) (ν : E × (κ → ℝ) → ℝ) (p : E × (κ → ℝ)) : ℝ :=
  fpAdjointSliceY g A₂₂ p.1 (fun y' ↦ ν (p.1, y')) p.2

/-- Definitional function equality for `ProbabilityTheory.fpAdjointY`. -/
lemma fpAdjointY_def (g : E × (κ → ℝ) → κ → ℝ) (A₂₂ : E × (κ → ℝ) → Matrix κ κ ℝ)
    (ν : E × (κ → ℝ) → ℝ) :
    fpAdjointY g A₂₂ ν = fun p ↦ fpAdjointSliceY g A₂₂ p.1 (fun y' ↦ ν (p.1, y')) p.2 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.fpAdjointY`. -/
@[grind =] lemma fpAdjointY_apply (g : E × (κ → ℝ) → κ → ℝ)
    (A₂₂ : E × (κ → ℝ) → Matrix κ κ ℝ) (ν : E × (κ → ℝ) → ℝ) (p : E × (κ → ℝ)) :
    fpAdjointY g A₂₂ ν p = fpAdjointSliceY g A₂₂ p.1 (fun y' ↦ ν (p.1, y')) p.2 := rfl

end BlockY

section BlockFull

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Full block formal $L^2$ Fokker–Planck adjoint operator
$\mathcal{L}^* = \mathcal{L}_x^* + \mathcal{L}_{xy}^* + \mathcal{L}_y^*$ on
$(\iota \to \mathbb{R}) \times (\kappa \to \mathbb{R})$. -/
noncomputable def fpAdjointFull (f : (ι → ℝ) × (κ → ℝ) → ι → ℝ)
    (g : (ι → ℝ) × (κ → ℝ) → κ → ℝ) (A₁₁ : (ι → ℝ) × (κ → ℝ) → Matrix ι ι ℝ)
    (A₁₂ : (ι → ℝ) × (κ → ℝ) → Matrix ι κ ℝ) (A₂₁ : (ι → ℝ) × (κ → ℝ) → Matrix κ ι ℝ)
    (A₂₂ : (ι → ℝ) × (κ → ℝ) → Matrix κ κ ℝ) (ν : (ι → ℝ) × (κ → ℝ) → ℝ)
    (p : (ι → ℝ) × (κ → ℝ)) : ℝ :=
  fpAdjointX f A₁₁ ν p + fpAdjointXY A₁₂ A₂₁ ν p + fpAdjointY g A₂₂ ν p

/-- Definitional function equality for `ProbabilityTheory.fpAdjointFull`. -/
lemma fpAdjointFull_def (f : (ι → ℝ) × (κ → ℝ) → ι → ℝ)
    (g : (ι → ℝ) × (κ → ℝ) → κ → ℝ) (A₁₁ : (ι → ℝ) × (κ → ℝ) → Matrix ι ι ℝ)
    (A₁₂ : (ι → ℝ) × (κ → ℝ) → Matrix ι κ ℝ) (A₂₁ : (ι → ℝ) × (κ → ℝ) → Matrix κ ι ℝ)
    (A₂₂ : (ι → ℝ) × (κ → ℝ) → Matrix κ κ ℝ) (ν : (ι → ℝ) × (κ → ℝ) → ℝ) :
    fpAdjointFull f g A₁₁ A₁₂ A₂₁ A₂₂ ν =
      fun p ↦ fpAdjointX f A₁₁ ν p + fpAdjointXY A₁₂ A₂₁ ν p + fpAdjointY g A₂₂ ν p := rfl

/-- Pointwise evaluation of `ProbabilityTheory.fpAdjointFull`. -/
@[grind =] lemma fpAdjointFull_apply (f : (ι → ℝ) × (κ → ℝ) → ι → ℝ)
    (g : (ι → ℝ) × (κ → ℝ) → κ → ℝ) (A₁₁ : (ι → ℝ) × (κ → ℝ) → Matrix ι ι ℝ)
    (A₁₂ : (ι → ℝ) × (κ → ℝ) → Matrix ι κ ℝ) (A₂₁ : (ι → ℝ) × (κ → ℝ) → Matrix κ ι ℝ)
    (A₂₂ : (ι → ℝ) × (κ → ℝ) → Matrix κ κ ℝ) (ν : (ι → ℝ) × (κ → ℝ) → ℝ)
    (p : (ι → ℝ) × (κ → ℝ)) :
    fpAdjointFull f g A₁₁ A₁₂ A₂₁ A₂₂ ν p =
      fpAdjointX f A₁₁ ν p + fpAdjointXY A₁₂ A₂₁ ν p + fpAdjointY g A₂₂ ν p := rfl

end BlockFull

end BlockOperators

section BlockTheorems

private lemma coordPartial_const_mul' {κ : Type*} [DecidableEq κ] (k : κ) (c : ℝ)
    (h : (κ → ℝ) → ℝ) (y : κ → ℝ) :
    coordPartial k (fun y' ↦ c * h y') y = c * coordPartial k h y := by
  rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
  exact deriv_const_mul_field c

section SliceAndFactorization

variable {E κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Vanishing of the Lebesgue $y$-integral of `ProbabilityTheory.fpAdjointSliceY` under
coordinate differentiability and $L^1(\mathrm{volume})$ flux integrability. -/
theorem integral_fpAdjointSliceY_eq_zero (g : E × (κ → ℝ) → κ → ℝ)
    (A₂₂ : E × (κ → ℝ) → Matrix κ κ ℝ) (x : E) {q : (κ → ℝ) → ℝ}
    (hg_diff : ∀ k : κ, ∀ y : κ → ℝ,
      Differentiable ℝ (fun t : ℝ ↦ g (x, Function.update y k t) k * q (Function.update y k t)))
    (hg_int : ∀ k : κ, Integrable (fun y ↦ g (x, y) k * q y) volume)
    (hdg_int : ∀ k : κ, Integrable (fun y ↦ coordPartial k (fun y' ↦ g (x, y') k * q y') y) volume)
    (hA_diff : ∀ k l : κ, ∀ y : κ → ℝ,
      Differentiable ℝ (fun t : ℝ ↦
        coordPartial k (fun y'' ↦ A₂₂ (x, y'') k l * q y'') (Function.update y l t)))
    (hA_int : ∀ k l : κ,
      Integrable (fun y ↦ coordPartial k (fun y'' ↦ A₂₂ (x, y'') k l * q y'') y) volume)
    (hdA_int : ∀ k l : κ,
      Integrable (fun y ↦
        coordPartial l (fun y' ↦ coordPartial k (fun y'' ↦ A₂₂ (x, y'') k l * q y'') y') y)
        volume) :
    ∫ y : κ → ℝ, fpAdjointSliceY g A₂₂ x q y = 0 := by
  have h1_int : Integrable
      (fun y : κ → ℝ ↦ ∑ k : κ, coordPartial k (fun y' ↦ g (x, y') k * q y') y) volume :=
    integrable_finsetSum _ fun k _ ↦ hdg_int k
  have h2_int : Integrable
      (fun y : κ → ℝ ↦ (1 / 2 : ℝ) * ∑ k : κ, ∑ l : κ,
        coordPartial l (fun y' ↦ coordPartial k (fun y'' ↦ A₂₂ (x, y'') k l * q y'') y') y)
      volume :=
    (integrable_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun l _ ↦ hdA_int k l).const_mul _
  have hsum1 : ∫ y : κ → ℝ, ∑ k : κ, coordPartial k (fun y' ↦ g (x, y') k * q y') y =
      ∑ k : κ, ∫ y : κ → ℝ, coordPartial k (fun y' ↦ g (x, y') k * q y') y :=
    integral_finsetSum _ fun k _ ↦ hdg_int k
  have hsum2 : ∫ y : κ → ℝ, ∑ k : κ, ∑ l : κ,
        coordPartial l (fun y' ↦ coordPartial k (fun y'' ↦ A₂₂ (x, y'') k l * q y'') y') y =
      ∑ k : κ, ∑ l : κ, ∫ y : κ → ℝ,
        coordPartial l (fun y' ↦ coordPartial k (fun y'' ↦ A₂₂ (x, y'') k l * q y'') y') y := by
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hdA_int k l]
    exact Finset.sum_congr rfl fun k _ ↦ integral_finsetSum _ fun l _ ↦ hdA_int k l
  simp_rw [fpAdjointSliceY_apply]
  rw [integral_add h1_int.fun_neg h2_int, integral_neg, integral_const_mul, hsum1, hsum2]
  have hz1 : ∑ k : κ, ∫ y : κ → ℝ, coordPartial k (fun y' ↦ g (x, y') k * q y') y = 0 :=
    Finset.sum_eq_zero fun k _ ↦
      integral_coordPartial_eq_zero k (hg_diff k) (hg_int k) (hdg_int k)
  have hz2 : ∑ k : κ, ∑ l : κ, ∫ y : κ → ℝ,
        coordPartial l (fun y' ↦ coordPartial k (fun y'' ↦ A₂₂ (x, y'') k l * q y'') y') y = 0 :=
    Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦
      integral_coordPartial_eq_zero l (hA_diff k l) (hA_int k l) (hdA_int k l)
  rw [hz1, hz2, neg_zero, mul_zero, add_zero]

/-- Vanishing of the Lebesgue $y$-integral of `ProbabilityTheory.fpAdjointY` along each $x$-fiber
under coordinate differentiability and $L^1(\mathrm{volume})$ flux integrability. -/
theorem integral_fpAdjointY_eq_zero (g : E × (κ → ℝ) → κ → ℝ)
    (A₂₂ : E × (κ → ℝ) → Matrix κ κ ℝ) (ν : E × (κ → ℝ) → ℝ) (x : E)
    (hg_diff : ∀ k : κ, ∀ y : κ → ℝ,
      Differentiable ℝ (fun t : ℝ ↦
        g (x, Function.update y k t) k * ν (x, Function.update y k t)))
    (hg_int : ∀ k : κ, Integrable (fun y ↦ g (x, y) k * ν (x, y)) volume)
    (hdg_int : ∀ k : κ,
      Integrable (fun y ↦ coordPartial k (fun y' ↦ g (x, y') k * ν (x, y')) y) volume)
    (hA_diff : ∀ k l : κ, ∀ y : κ → ℝ,
      Differentiable ℝ (fun t : ℝ ↦
        coordPartial k (fun y'' ↦ A₂₂ (x, y'') k l * ν (x, y'')) (Function.update y l t)))
    (hA_int : ∀ k l : κ,
      Integrable (fun y ↦ coordPartial k (fun y'' ↦ A₂₂ (x, y'') k l * ν (x, y'')) y) volume)
    (hdA_int : ∀ k l : κ,
      Integrable (fun y ↦
        coordPartial l (fun y' ↦ coordPartial k (fun y'' ↦ A₂₂ (x, y'') k l * ν (x, y'')) y') y)
        volume) :
    ∫ y : κ → ℝ, fpAdjointY g A₂₂ ν (x, y) = 0 :=
  integral_fpAdjointSliceY_eq_zero g A₂₂ x hg_diff hg_int hdg_int hA_diff hA_int hdA_int

/-- **Product-density factorization** of `ProbabilityTheory.fpAdjointY`: since derivatives in
`fpAdjointY` act solely on the fast coordinates $y \in \kappa \to \mathbb{R}$, any product density
$p \mapsto c(p_1) q(p_1, p_2)$ factors unconditionally as
$(\mathcal{L}_y^* (c \cdot q))(x, y) = c(x)\,(\mathcal{L}_{y; x}^* q(x))(y)$. -/
theorem fpAdjointY_mul (g : E × (κ → ℝ) → κ → ℝ) (A₂₂ : E × (κ → ℝ) → Matrix κ κ ℝ)
    (c : E → ℝ) (q : E → (κ → ℝ) → ℝ) (x : E) (y : κ → ℝ) :
    fpAdjointY g A₂₂ (fun p ↦ c p.1 * q p.1 p.2) (x, y) =
      c x * fpAdjointSliceY g A₂₂ x (q x) y := by
  rw [fpAdjointY_apply, fpAdjointSliceY_apply, fpAdjointSliceY_apply]
  have h1 : ∀ k : κ,
      coordPartial k (fun y' ↦ g (x, y') k * (c x * q x y')) y =
        c x * coordPartial k (fun y' ↦ g (x, y') k * q x y') y := fun k ↦ by
    have hfun : (fun y' ↦ g (x, y') k * (c x * q x y')) =
        fun y' ↦ c x * (g (x, y') k * q x y') := funext fun y' ↦ by ring
    rw [hfun, coordPartial_const_mul']
  have h2 : ∀ k l : κ,
      coordPartial l
          (fun y' ↦ coordPartial k (fun y'' ↦ A₂₂ (x, y'') k l * (c x * q x y'')) y') y =
        c x * coordPartial l
          (fun y' ↦ coordPartial k (fun y'' ↦ A₂₂ (x, y'') k l * q x y'') y') y :=
    fun k l ↦ by
      have hinner :
          (fun y' ↦ coordPartial k (fun y'' ↦ A₂₂ (x, y'') k l * (c x * q x y'')) y') =
            fun y' ↦ c x * coordPartial k (fun y'' ↦ A₂₂ (x, y'') k l * q x y'') y' :=
        funext fun y' ↦ by
          have hfun : (fun y'' ↦ A₂₂ (x, y'') k l * (c x * q x y'')) =
              fun y'' ↦ c x * (A₂₂ (x, y'') k l * q x y'') := funext fun y'' ↦ by ring
          rw [hfun, coordPartial_const_mul']
      rw [hinner, coordPartial_const_mul']
  simp_rw [h1, h2, ← Finset.mul_sum]
  ring

end SliceAndFactorization

section KernelSplitting

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Kernel-splitting equivalence** for block Fokker–Planck stationarity of a factored density
$\nu(x, y) = \bar{\nu}(x) q(x, y)$ with $\bar{\nu}(x) > 0$: assuming the frozen fast adjoint
equation $\mathcal{L}_{y; x}^* \rho_{\mathrm{frozen}}(x) = 0$ holds and solutions in
$\ker(\mathcal{L}_{y; x}^*)$ are unique within an admissible class $\mathcal{A}(x)$ containing
$q(x)$, full stationarity $\mathcal{L}^* \nu = 0$ together with $q(x) = \rho_{\mathrm{frozen}}(x)$
is equivalent to the decoupled system $\mathcal{L}_x^* \nu = -\mathcal{L}_{xy}^* \nu$ and
$\mathcal{L}_y^* \nu = 0$. -/
theorem fpAdjointFull_eq_zero_and_eq_frozen_iff
    {f : (ι → ℝ) × (κ → ℝ) → ι → ℝ} {g : (ι → ℝ) × (κ → ℝ) → κ → ℝ}
    {A₁₁ : (ι → ℝ) × (κ → ℝ) → Matrix ι ι ℝ} {A₁₂ : (ι → ℝ) × (κ → ℝ) → Matrix ι κ ℝ}
    {A₂₁ : (ι → ℝ) × (κ → ℝ) → Matrix κ ι ℝ} {A₂₂ : (ι → ℝ) × (κ → ℝ) → Matrix κ κ ℝ}
    {ν : (ι → ℝ) × (κ → ℝ) → ℝ} {ν_bar : (ι → ℝ) → ℝ}
    {q ρ_frozen : (ι → ℝ) → (κ → ℝ) → ℝ} {𝒜 : (ι → ℝ) → Set ((κ → ℝ) → ℝ)}
    (hν : ∀ p, ν p = ν_bar p.1 * q p.1 p.2)
    (hν_bar_pos : ∀ x, 0 < ν_bar x)
    (hfrozen : ∀ x y, fpAdjointSliceY g A₂₂ x (ρ_frozen x) y = 0)
    (hq_mem : ∀ x, q x ∈ 𝒜 x)
    (huniq : ∀ x, ∀ r ∈ 𝒜 x, (∀ y, fpAdjointSliceY g A₂₂ x r y = 0) → r = ρ_frozen x) :
    ((∀ x y, fpAdjointFull f g A₁₁ A₁₂ A₂₁ A₂₂ ν (x, y) = 0) ∧ (∀ x, q x = ρ_frozen x)) ↔
      ((∀ x y, fpAdjointX f A₁₁ ν (x, y) = -fpAdjointXY A₁₂ A₂₁ ν (x, y)) ∧
        (∀ x y, fpAdjointY g A₂₂ ν (x, y) = 0)) := by
  have hν_eq : ν = fun p ↦ ν_bar p.1 * q p.1 p.2 := funext hν
  constructor
  · rintro ⟨hfull, hq⟩
    have hY : ∀ x y, fpAdjointY g A₂₂ ν (x, y) = 0 := fun x y ↦ by
      rw [hν_eq, fpAdjointY_mul, hq x, hfrozen x y, mul_zero]
    refine ⟨fun x y ↦ ?_, hY⟩
    have h := hfull x y
    rw [fpAdjointFull_apply, hY x y, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  · rintro ⟨hX_XY, hY⟩
    refine ⟨fun x y ↦ ?_, fun x ↦ huniq x (q x) (hq_mem x) fun y ↦ ?_⟩
    · rw [fpAdjointFull_apply, hX_XY x y, hY x y, neg_add_cancel, zero_add]
    · have hy := hY x y
      rw [hν_eq, fpAdjointY_mul] at hy
      exact (mul_eq_zero.mp hy).resolve_left (hν_bar_pos x).ne'

end KernelSplitting

end BlockTheorems

end BlockFokkerPlanckAdjoint

section GibbsFreeEnergy

variable {ι F : Type*} [DecidableEq ι] [MeasurableSpace F]

/-- **Free-energy / Gibbs logarithmic coordinate derivative**: under local dominated
differentiation hypotheses on $y \mapsto \exp(-V(x, y))$ along coordinate $i \in \iota$ and strict
positivity of the partition integral $Z(x) = \int \exp(-V(x, y))\,\mathrm{d}\mu(y)$, we have
$\partial_i \log Z(x) =
  -\int \partial_{x_i} V(x, y)\,\frac{\exp(-V(x, y))}{Z(x)}\,\mathrm{d}\mu(y)$. -/
theorem coordPartial_log_integral_exp_neg (μ : Measure F) (V : (ι → ℝ) × F → ℝ)
    (i : ι) (x : ι → ℝ) {s : Set ℝ} (hs : s ∈ 𝓝 (x i))
    (hV_meas : ∀ᶠ t in 𝓝 (x i),
      AEStronglyMeasurable (fun y ↦ Real.exp (-V (Function.update x i t, y))) μ)
    (hV_int : Integrable (fun y ↦ Real.exp (-V (x, y))) μ)
    (hV_diff : ∀ᵐ y ∂μ, ∀ t ∈ s, DifferentiableAt ℝ (fun t' ↦ V (Function.update x i t', y)) t)
    (hdV_meas : AEStronglyMeasurable
      (fun y ↦ coordPartial i (fun x' ↦ V (x', y)) x * Real.exp (-V (x, y))) μ)
    {bound : F → ℝ} (hbound_int : Integrable bound μ)
    (hbound : ∀ᵐ y ∂μ, ∀ t ∈ s,
      |coordPartial i (fun x' ↦ V (x', y)) (Function.update x i t) *
        Real.exp (-V (Function.update x i t, y))| ≤ bound y)
    (hZ_pos : 0 < ∫ y, Real.exp (-V (x, y)) ∂μ) :
    coordPartial i (fun x' ↦ Real.log (∫ y, Real.exp (-V (x', y)) ∂μ)) x =
      -∫ y, coordPartial i (fun x' ↦ V (x', y)) x *
        (Real.exp (-V (x, y)) / ∫ y', Real.exp (-V (x, y')) ∂μ) ∂μ := by
  let Z : (ι → ℝ) → ℝ := fun x' ↦ ∫ y, Real.exp (-V (x', y)) ∂μ
  let Ff : ℝ → F → ℝ := fun t y ↦ Real.exp (-V (Function.update x i t, y))
  let Ff' : ℝ → F → ℝ := fun t y ↦
    -coordPartial i (fun x' ↦ V (x', y)) (Function.update x i t) *
      Real.exp (-V (Function.update x i t, y))
  have hupdate_self : Function.update x i (x i) = x := Function.update_eq_self i x
  have hF_int : Integrable (Ff (x i)) μ := by simpa only [Ff, hupdate_self] using hV_int
  have hF'_meas : AEStronglyMeasurable (Ff' (x i)) μ := by
    simpa only [Ff', hupdate_self, neg_mul] using hdV_meas.fun_neg
  have h_bound : ∀ᵐ y ∂μ, ∀ t ∈ s, ‖Ff' t y‖ ≤ bound y := by
    filter_upwards [hbound] with y hy t ht
    simpa only [Ff', Real.norm_eq_abs, neg_mul, abs_neg] using hy t ht
  have h_diff : ∀ᵐ y ∂μ, ∀ t ∈ s, HasDerivAt (Ff · y) (Ff' t y) t := by
    filter_upwards [hV_diff] with y hy t ht
    have hV_at : HasDerivAt (fun t' ↦ V (Function.update x i t', y))
        (coordPartial i (fun x' ↦ V (x', y)) (Function.update x i t)) t := by
      have hfun : (fun t' : ℝ ↦ V (Function.update (Function.update x i t) i t', y)) =
          fun t' : ℝ ↦ V (Function.update x i t', y) := funext fun t' ↦ by
        refine congrArg V (Prod.ext (funext fun j ↦ ?_) rfl)
        by_cases hj : j = i <;> simp [hj]
      have hcp : coordPartial i (fun x' ↦ V (x', y)) (Function.update x i t) =
          deriv (fun t' ↦ V (Function.update x i t', y)) t := by
        rw [coordPartial_eq_deriv_update, hfun, Function.update_self]
      rw [hcp]
      exact (hy t ht).hasDerivAt
    have hneg : HasDerivAt (fun t' ↦ -V (Function.update x i t', y))
        (-coordPartial i (fun x' ↦ V (x', y)) (Function.update x i t)) t := hV_at.neg
    simpa only [Ff, Ff', mul_comm] using hneg.exp
  obtain ⟨_, hZ_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hV_meas hF_int hF'_meas h_bound hbound_int h_diff
  have hZ_ne : Z (Function.update x i (x i)) ≠ 0 := by
    simpa only [Z, hupdate_self] using hZ_pos.ne'
  have hlog_deriv : HasDerivAt (fun t ↦ Real.log (Z (Function.update x i t)))
      ((∫ y, Ff' (x i) y ∂μ) / Z x) (x i) := by
    simpa only [Z, Ff, hupdate_self] using hZ_deriv.log hZ_ne
  rw [coordPartial_eq_deriv_update, hlog_deriv.deriv]
  have hfact : (fun y ↦ Ff' (x i) y) =
      fun y ↦ -(coordPartial i (fun x' ↦ V (x', y)) x * Real.exp (-V (x, y))) := by
    ext y; simp only [Ff', hupdate_self, neg_mul]
  rw [hfact, integral_neg, neg_div, ← integral_div]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [mul_div_assoc]

end GibbsFreeEnergy

section GaussianWitnesses

/-- Separable isotropic quadratic potential
$V(x, y) = \frac{1}{2}(x_0^2 + y_0^2)$ on $(\mathrm{Fin}\,1 \to \mathbb{R}) \times
(\mathrm{Fin}\,1 \to \mathbb{R})$. -/
noncomputable def separableGaussianPotential (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : ℝ :=
  (p.1 0 ^ 2 + p.2 0 ^ 2) / 2

/-- Definitional equality for `ProbabilityTheory.separableGaussianPotential`. -/
lemma separableGaussianPotential_def :
    separableGaussianPotential =
      fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (p.1 0 ^ 2 + p.2 0 ^ 2) / 2 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.separableGaussianPotential`. -/
@[simp, grind =] lemma separableGaussianPotential_apply (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    separableGaussianPotential p = (p.1 0 ^ 2 + p.2 0 ^ 2) / 2 := rfl

private lemma coordPartial_fin_one_exp_neg_sq_half (c : ℝ) (z : Fin 1 → ℝ) :
    coordPartial (0 : Fin 1) (fun w : Fin 1 → ℝ ↦ c * Real.exp (-(w 0 ^ 2 / 2))) z =
      -z 0 * (c * Real.exp (-(z 0 ^ 2 / 2))) := by
  rw [coordPartial_eq_deriv_update]
  have hfun : (fun t : ℝ ↦ c * Real.exp (-(Function.update z 0 t 0 ^ 2 / 2))) =
      fun t : ℝ ↦ c * Real.exp (-(t ^ 2 / 2)) := funext fun t ↦ by simp
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-z 0) (z 0) := by
    convert ((hasDerivAt_pow 2 (z 0)).div_const 2).neg using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ c * Real.exp (-(t ^ 2 / 2)))
      (c * (Real.exp (-(z 0 ^ 2 / 2)) * -z 0)) (z 0) := h1.exp.const_mul c
  rw [h2.deriv]; ring

private lemma coordPartial_fin_one_mul_exp_neg_sq_half (c : ℝ) (z : Fin 1 → ℝ) :
    coordPartial (0 : Fin 1) (fun w : Fin 1 → ℝ ↦ (-w 0) * (c * Real.exp (-(w 0 ^ 2 / 2)))) z =
      (z 0 ^ 2 - 1) * (c * Real.exp (-(z 0 ^ 2 / 2))) := by
  rw [coordPartial_eq_deriv_update]
  have hfun : (fun t : ℝ ↦
        (-Function.update z 0 t 0) * (c * Real.exp (-(Function.update z 0 t 0 ^ 2 / 2)))) =
      fun t : ℝ ↦ (-t) * (c * Real.exp (-(t ^ 2 / 2))) := funext fun t ↦ by simp
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) (z 0) := (hasDerivAt_id (z 0)).neg
  have hsq : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-z 0) (z 0) := by
    convert ((hasDerivAt_pow 2 (z 0)).div_const 2).neg using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ c * Real.exp (-(t ^ 2 / 2)))
      ((-z 0) * (c * Real.exp (-(z 0 ^ 2 / 2)))) (z 0) := by
    convert hsq.exp.const_mul c using 1
    ring
  rw [(h1.fun_mul h2).deriv]; ring

private lemma coordPartial_two_fin_one_exp_neg_sq_half (c : ℝ) (z : Fin 1 → ℝ) :
    coordPartial (0 : Fin 1) (fun w : Fin 1 → ℝ ↦
        coordPartial (0 : Fin 1) (fun u : Fin 1 → ℝ ↦ c * Real.exp (-(u 0 ^ 2 / 2))) w) z =
      (z 0 ^ 2 - 1) * (c * Real.exp (-(z 0 ^ 2 / 2))) := by
  have hfun : (fun w : Fin 1 → ℝ ↦
        coordPartial (0 : Fin 1) (fun u : Fin 1 → ℝ ↦ c * Real.exp (-(u 0 ^ 2 / 2))) w) =
      fun w : Fin 1 → ℝ ↦ (-w 0) * (c * Real.exp (-(w 0 ^ 2 / 2))) :=
    funext fun w ↦ coordPartial_fin_one_exp_neg_sq_half c w
  rw [hfun, coordPartial_fin_one_mul_exp_neg_sq_half]

/-- Separable Gaussian stationary witness (slow block): for
$V(x, y) = \frac{1}{2}(x_0^2 + y_0^2)$, drift $f(x, y) = -x$, and diffusion matrix $A_{11} = 2 I_1$,
the slow Fokker–Planck adjoint `fpAdjointX` vanishes identically on
$\nu(x, y) = \exp(-V(x, y))$. -/
theorem fpAdjointX_separableGaussian (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    fpAdjointX
      (fun (q : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (_ : Fin 1) ↦ -q.1 0)
      (fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun q ↦ Real.exp (-separableGaussianPotential q)) p = 0 := by
  rw [fpAdjointX_apply]
  simp only [Fin.sum_univ_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    separableGaussianPotential_apply]
  have hexp : ∀ x' : Fin 1 → ℝ,
      Real.exp (-((x' 0 ^ 2 + p.2 0 ^ 2) / 2)) =
        Real.exp (-(p.2 0 ^ 2 / 2)) * Real.exp (-(x' 0 ^ 2 / 2)) := fun x' ↦ by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : coordPartial (0 : Fin 1)
      (fun x' ↦ (-x' 0) * Real.exp (-((x' 0 ^ 2 + p.2 0 ^ 2) / 2))) p.1 =
      (p.1 0 ^ 2 - 1) * (Real.exp (-(p.2 0 ^ 2 / 2)) * Real.exp (-(p.1 0 ^ 2 / 2))) := by
    simp_rw [hexp]
    exact coordPartial_fin_one_mul_exp_neg_sq_half (Real.exp (-(p.2 0 ^ 2 / 2))) p.1
  have h2 : coordPartial (0 : Fin 1) (fun x' ↦
      coordPartial (0 : Fin 1)
        (fun x'' ↦ (2 : ℝ) * Real.exp (-((x'' 0 ^ 2 + p.2 0 ^ 2) / 2))) x') p.1 =
      (p.1 0 ^ 2 - 1) * ((2 * Real.exp (-(p.2 0 ^ 2 / 2))) * Real.exp (-(p.1 0 ^ 2 / 2))) := by
    have hfun : (fun x'' : Fin 1 → ℝ ↦ (2 : ℝ) * Real.exp (-((x'' 0 ^ 2 + p.2 0 ^ 2) / 2))) =
        fun x'' ↦ (2 * Real.exp (-(p.2 0 ^ 2 / 2))) * Real.exp (-(x'' 0 ^ 2 / 2)) :=
      funext fun x'' ↦ by rw [hexp x'']; ring
    simp_rw [hfun]
    exact coordPartial_two_fin_one_exp_neg_sq_half (2 * Real.exp (-(p.2 0 ^ 2 / 2))) p.1
  rw [h1, h2]; ring

/-- Separable Gaussian stationary witness (fast block): for
$V(x, y) = \frac{1}{2}(x_0^2 + y_0^2)$, drift $g(x, y) = -y$, and diffusion matrix $A_{22} = 2 I_1$,
the fast Fokker–Planck adjoint `fpAdjointY` vanishes identically on
$\nu(x, y) = \exp(-V(x, y))$. -/
theorem fpAdjointY_separableGaussian (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    fpAdjointY
      (fun (q : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (_ : Fin 1) ↦ -q.2 0)
      (fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun q ↦ Real.exp (-separableGaussianPotential q)) p = 0 := by
  rw [fpAdjointY_apply, fpAdjointSliceY_apply]
  simp only [Fin.sum_univ_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    separableGaussianPotential_apply]
  have hexp : ∀ y' : Fin 1 → ℝ,
      Real.exp (-((p.1 0 ^ 2 + y' 0 ^ 2) / 2)) =
        Real.exp (-(p.1 0 ^ 2 / 2)) * Real.exp (-(y' 0 ^ 2 / 2)) := fun y' ↦ by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : coordPartial (0 : Fin 1)
      (fun y' ↦ (-y' 0) * Real.exp (-((p.1 0 ^ 2 + y' 0 ^ 2) / 2))) p.2 =
      (p.2 0 ^ 2 - 1) * (Real.exp (-(p.1 0 ^ 2 / 2)) * Real.exp (-(p.2 0 ^ 2 / 2))) := by
    simp_rw [hexp]
    exact coordPartial_fin_one_mul_exp_neg_sq_half (Real.exp (-(p.1 0 ^ 2 / 2))) p.2
  have h2 : coordPartial (0 : Fin 1) (fun y' ↦
      coordPartial (0 : Fin 1)
        (fun y'' ↦ (2 : ℝ) * Real.exp (-((p.1 0 ^ 2 + y'' 0 ^ 2) / 2))) y') p.2 =
      (p.2 0 ^ 2 - 1) * ((2 * Real.exp (-(p.1 0 ^ 2 / 2))) * Real.exp (-(p.2 0 ^ 2 / 2))) := by
    have hfun : (fun y'' : Fin 1 → ℝ ↦ (2 : ℝ) * Real.exp (-((p.1 0 ^ 2 + y'' 0 ^ 2) / 2))) =
        fun y'' ↦ (2 * Real.exp (-(p.1 0 ^ 2 / 2))) * Real.exp (-(y'' 0 ^ 2 / 2)) :=
      funext fun y'' ↦ by rw [hexp y'']; ring
    simp_rw [hfun]
    exact coordPartial_two_fin_one_exp_neg_sq_half (2 * Real.exp (-(p.1 0 ^ 2 / 2))) p.2
  rw [h1, h2]; ring

/-- Joint separable Gaussian stationary witness on the nontrivial product space
$(\mathrm{Fin}\,1 \to \mathbb{R}) \times (\mathrm{Fin}\,1 \to \mathbb{R})$: `fpAdjointFull`
vanishes identically on $\nu(x, y) = \exp(-V(x, y))$ with zero cross-diffusion. -/
theorem fpAdjointFull_separableGaussian (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    Nontrivial ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ∧
      fpAdjointFull
        (fun (q : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (_ : Fin 1) ↦ -q.1 0)
        (fun (q : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (_ : Fin 1) ↦ -q.2 0)
        (fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (0 : (Fin 1 → ℝ) × (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ)
        (0 : (Fin 1 → ℝ) × (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ)
        (fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun q ↦ Real.exp (-separableGaussianPotential q)) p = 0 := by
  refine ⟨inferInstance, ?_⟩
  rw [fpAdjointFull_apply, fpAdjointX_separableGaussian p, fpAdjointY_separableGaussian p]
  have hXY : fpAdjointXY
      (0 : (Fin 1 → ℝ) × (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ)
      (0 : (Fin 1 → ℝ) × (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ)
      (fun q ↦ Real.exp (-separableGaussianPotential q)) p = 0 := by
    simp only [fpAdjointXY_apply, Pi.zero_apply, Matrix.zero_apply, zero_mul]
    have hcz : ∀ (i : Fin 1) (x' : Fin 1 → ℝ),
        coordPartial i (fun _ : Fin 1 → ℝ ↦ (0 : ℝ)) x' = 0 := fun i x' ↦ by
      rw [coordPartial_eq_deriv_update, deriv_const]
    simp only [hcz, Finset.sum_const_zero, add_zero, mul_zero]
  rw [hXY, zero_add, add_zero]

/-- Explicit value of `ProbabilityTheory.fpAdjointY` on the separable Gaussian density when
perturbed by the linear slow-to-fast coupling drift $g(x, y) = x - y$: at $(1, 1)$ it equals
$\exp(-1) > 0$. -/
theorem fpAdjointY_coupled_at_one :
    fpAdjointY
      (fun (q : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (_ : Fin 1) ↦ q.1 0 - q.2 0)
      (fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun q ↦ Real.exp (-separableGaussianPotential q))
      (fun _ ↦ 1, fun _ ↦ 1) = Real.exp (-1) := by
  let x₁ : Fin 1 → ℝ := fun _ ↦ 1
  let y₁ : Fin 1 → ℝ := fun _ ↦ 1
  have hsep := fpAdjointY_separableGaussian (x₁, y₁)
  rw [fpAdjointY_apply, fpAdjointSliceY_apply] at hsep ⊢
  simp only [Fin.sum_univ_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    separableGaussianPotential_apply] at hsep ⊢
  have hexp : ∀ y' : Fin 1 → ℝ,
      Real.exp (-((x₁ 0 ^ 2 + y' 0 ^ 2) / 2)) =
        Real.exp (-(x₁ 0 ^ 2 / 2)) * Real.exp (-(y' 0 ^ 2 / 2)) := fun y' ↦ by
    rw [← Real.exp_add]; congr 1; ring
  have hsplit : coordPartial (0 : Fin 1)
      (fun y' ↦ (x₁ 0 - y' 0) * Real.exp (-((x₁ 0 ^ 2 + y' 0 ^ 2) / 2))) y₁ =
      coordPartial (0 : Fin 1)
        (fun y' ↦ x₁ 0 * Real.exp (-((x₁ 0 ^ 2 + y' 0 ^ 2) / 2))) y₁ +
      coordPartial (0 : Fin 1)
        (fun y' ↦ (-y' 0) * Real.exp (-((x₁ 0 ^ 2 + y' 0 ^ 2) / 2))) y₁ := by
    rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
    have hfun : (fun t : ℝ ↦
        (x₁ 0 - Function.update y₁ 0 t 0) *
          Real.exp (-((x₁ 0 ^ 2 + Function.update y₁ 0 t 0 ^ 2) / 2))) =
        fun t : ℝ ↦
          x₁ 0 * Real.exp (-((x₁ 0 ^ 2 + t ^ 2) / 2)) +
            (-t) * Real.exp (-((x₁ 0 ^ 2 + t ^ 2) / 2)) := funext fun t ↦ by
      simp only [Function.update_self]; ring
    have hfun1 : (fun t : ℝ ↦
        x₁ 0 * Real.exp (-((x₁ 0 ^ 2 + Function.update y₁ 0 t 0 ^ 2) / 2))) =
        fun t : ℝ ↦ x₁ 0 * Real.exp (-((x₁ 0 ^ 2 + t ^ 2) / 2)) := funext fun t ↦ by simp
    have hfun2 : (fun t : ℝ ↦
        (-Function.update y₁ 0 t 0) *
          Real.exp (-((x₁ 0 ^ 2 + Function.update y₁ 0 t 0 ^ 2) / 2))) =
        fun t : ℝ ↦ (-t) * Real.exp (-((x₁ 0 ^ 2 + t ^ 2) / 2)) := funext fun t ↦ by simp
    rw [hfun, hfun1, hfun2]
    have hd1 : DifferentiableAt ℝ
        (fun t : ℝ ↦ x₁ 0 * Real.exp (-((x₁ 0 ^ 2 + t ^ 2) / 2))) (y₁ 0) := by
      fun_prop
    have hd2 : DifferentiableAt ℝ
        (fun t : ℝ ↦ (-t) * Real.exp (-((x₁ 0 ^ 2 + t ^ 2) / 2))) (y₁ 0) := by
      fun_prop
    exact deriv_fun_add hd1 hd2
  have hcoup : coordPartial (0 : Fin 1)
      (fun y' ↦ x₁ 0 * Real.exp (-((x₁ 0 ^ 2 + y' 0 ^ 2) / 2))) y₁ =
      -y₁ 0 * ((x₁ 0 * Real.exp (-(x₁ 0 ^ 2 / 2))) * Real.exp (-(y₁ 0 ^ 2 / 2))) := by
    have hfun : (fun y' : Fin 1 → ℝ ↦ x₁ 0 * Real.exp (-((x₁ 0 ^ 2 + y' 0 ^ 2) / 2))) =
        fun y' ↦ (x₁ 0 * Real.exp (-(x₁ 0 ^ 2 / 2))) * Real.exp (-(y' 0 ^ 2 / 2)) :=
      funext fun y' ↦ by rw [hexp y']; ring
    simp_rw [hfun]
    exact coordPartial_fin_one_exp_neg_sq_half (x₁ 0 * Real.exp (-(x₁ 0 ^ 2 / 2))) y₁
  rw [hsplit, hcoup]
  have hexp1 : Real.exp (-(x₁ 0 ^ 2 / 2)) * Real.exp (-(y₁ 0 ^ 2 / 2)) = Real.exp (-1) := by
    rw [← Real.exp_add]; congr 1; simp [x₁, y₁]; norm_num
  have hzero : -(coordPartial (0 : Fin 1)
      (fun y' ↦ (-y' 0) * Real.exp (-((x₁ 0 ^ 2 + y' 0 ^ 2) / 2))) y₁) +
      (1 / 2 : ℝ) * coordPartial (0 : Fin 1) (fun y' ↦
        coordPartial (0 : Fin 1)
          (fun y'' ↦ (2 : ℝ) * Real.exp (-((x₁ 0 ^ 2 + y'' 0 ^ 2) / 2))) y') y₁ = 0 := hsep
  have hx1 : x₁ 0 = 1 := rfl
  have hy1 : y₁ 0 = 1 := rfl
  linarith [hexp1, hx1, hy1]

/-- Coupled negative witness on the nontrivial product space
$(\mathrm{Fin}\,1 \to \mathbb{R}) \times (\mathrm{Fin}\,1 \to \mathbb{R})$: with coupled fast drift
$g(x, y) = x - y$, the product Gaussian density $\nu(x, y) = \exp(-V(x, y))$ fails
$\mathcal{L}_y^* \nu = 0$. -/
theorem fpAdjointY_coupled_ne_zero :
    Nontrivial ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ∧
      fpAdjointY
        (fun (q : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (_ : Fin 1) ↦ q.1 0 - q.2 0)
        (fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun q ↦ Real.exp (-separableGaussianPotential q)) ≠ 0 := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have hval := congrFun h (fun _ ↦ 1, fun _ ↦ 1)
  rw [fpAdjointY_coupled_at_one, Pi.zero_apply] at hval
  exact (Real.exp_pos (-1)).ne' hval

end GaussianWitnesses

end ProbabilityTheory
