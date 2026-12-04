module

public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Optimization.Control.Controllability.Steering
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Matrix.Basis
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Averaged Controllability of Continuum Linear Ensemble Systems

This module develops Zuazua's averaged controllability theory for parameter-dependent
continuous-time linear control systems
$$\dot{x}(t, \omega) = A(\omega)\,x(t, \omega) + B(\omega)\,u(t),
\qquad x(0, \omega) = \chi_0(\omega)$$
indexed by a measurable parameter space $(\Omega, \mu)$ with finite measure $\mu$:

1. **Bounded measurable matrix and vector families**: entrywise measurable and uniformly bounded
   families `Matrix.IsBoundedMeasurable` and `Matrix.IsBoundedMeasurableVec`, algebra and matrix
   product/power/exponential closure, finite-measure Bochner integrability, and equivalence with
   `L2Operator` norm bounds.
2. **Ensemble trajectories and averaged states**: parameter-wise variation-of-constants
   trajectories `Matrix.ensembleState` (connected to integral and differential ODE
   characterizations), Bochner averaged state `Matrix.averagedEnsembleState`, and Fubini
   superposition splitting.
3. **Averaged impulse kernel, Kalman blocks, and Gramian**: the averaged controllability block
   $K_k = \int_\Omega A(\omega)^k B(\omega)\,d\mu(\omega)$ (`Matrix.averagedControllabilityBlock`)
   and its columns `Matrix.averagedControllabilityCol`, the averaged impulse kernel
   $M(t) = \int_\Omega e^{t A(\omega)} B(\omega)\,d\mu(\omega)$ (`Matrix.averagedKernel`)
   together with its entire power-series expansion and iterated derivatives at $t = 0$, and the
   averaged controllability Gramian `Matrix.averagedControllabilityGramian`.
4. **Zuazua's averaged controllability characterizations**: equivalence of
   `Matrix.IsAveragedControllable μ A B` with positive definiteness and invertibility of the
   averaged controllability Gramian, explicit continuous Gramian steering
   `Matrix.averagedEnsembleState_gramianSteeringControl`, left-annihilator triviality, column span
   completeness, and full-rank finite submatrices.
5. **Concrete `Fin 2` separation witnesses**: an averaged controllable system on `Fin 2` with
   uniform probability measure whose individual fibers are uncontrollable, and a system whose
   fibers are controllable yet whose ensemble fails averaged controllability.

## Main declarations

- `Matrix.IsBoundedMeasurable`, `Matrix.IsBoundedMeasurableVec`,
  `Matrix.isBoundedMeasurable_iff_norm_le`.
- `Matrix.ensembleState`, `Matrix.averagedEnsembleState`,
  `Matrix.ensembleState_eq_of_integralEq`, `Matrix.ensembleState_eq_of_hasDerivAt`,
  `Matrix.averagedEnsembleState_eq_of_integralEq`,
  `Matrix.averagedEnsembleState_eq_of_hasDerivAt`.
- `Matrix.IsAveragedControllable`, `Matrix.averagedControllabilityBlock`,
  `Matrix.averagedControllabilityCol`, `Matrix.averagedKernel`,
  `Matrix.hasSum_averagedControllabilityBlock_eq_averagedKernel`,
  `Matrix.hasFPowerSeriesOnBall_averagedKernel`, `Matrix.contDiff_averagedKernel`,
  `Matrix.iteratedDeriv_averagedKernel_zero`,
  `Matrix.averagedEnsembleState_eq_averagedKernel_integral`.
- `Matrix.averagedControllabilityGramian`, `Matrix.isSymm_averagedControllabilityGramian`,
  `Matrix.dotProduct_averagedControllabilityGramian_mulVec`,
  `Matrix.posSemidef_averagedControllabilityGramian`,
  `Matrix.averagedEnsembleState_gramianSteeringControl`,
  `Matrix.isAveragedControllable_iff_posDef_averagedControllabilityGramian`,
  `Matrix.isAveragedControllable_iff_isUnit_averagedControllabilityGramian`,
  `Matrix.isAveragedControllable_iff_forall_vecMul_eq_zero`,
  `Matrix.isAveragedControllable_iff_span_col_eq_top`,
  `Matrix.isAveragedControllable_iff_exists_fin_submatrix_rank`,
  `Matrix.isAveragedControllable_iff_exists_card_submatrix_rank`.
- `Matrix.uniformFinTwoMeasure`,
  `Matrix.exists_isAveragedControllable_of_not_isControllable_fin_two`,
  `Matrix.exists_not_isAveragedControllable_of_isControllable_fin_two`,
  `Matrix.exists_isAveragedControllable_and_not_fin_two`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Bounded measurable matrix and vector families -/

section BoundedMeasurable

section Core
variable {α β n Ω : Type*} [MeasurableSpace Ω]

/-- A matrix family $M : \Omega \to M_{\alpha \times \beta}(\mathbb{R})$ is bounded and
measurable if every entry is measurable and entries are uniformly bounded across $\Omega$,
$\alpha$, and $\beta$. -/
def IsBoundedMeasurable (M : Ω → Matrix α β ℝ) : Prop :=
  (∀ i j, Measurable fun ω ↦ M ω i j) ∧ ∃ C : ℝ, ∀ ω i j, |M ω i j| ≤ C

/-- Definitional formula for `Matrix.IsBoundedMeasurable`. -/
theorem isBoundedMeasurable_def (M : Ω → Matrix α β ℝ) :
    IsBoundedMeasurable M =
      ((∀ i j, Measurable fun ω ↦ M ω i j) ∧ ∃ C : ℝ, ∀ ω i j, |M ω i j| ≤ C) := rfl

/-- Equivalence characterization of `Matrix.IsBoundedMeasurable`. -/
lemma isBoundedMeasurable_iff (M : Ω → Matrix α β ℝ) :
    IsBoundedMeasurable M ↔
      (∀ i j, Measurable fun ω ↦ M ω i j) ∧ ∃ C : ℝ, ∀ ω i j, |M ω i j| ≤ C := Iff.rfl

/-- Every entry of a bounded measurable matrix family is measurable. -/
lemma IsBoundedMeasurable.measurable_apply {M : Ω → Matrix α β ℝ} (hM : IsBoundedMeasurable M)
    (i : α) (j : β) : Measurable fun ω ↦ M ω i j := hM.1 i j

/-- Every bounded measurable matrix family admits a uniform nonnegative entrywise bound. -/
lemma IsBoundedMeasurable.exists_abs_le {M : Ω → Matrix α β ℝ} (hM : IsBoundedMeasurable M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω i j, |M ω i j| ≤ C :=
  let ⟨C, hC⟩ := hM.2
  ⟨max C 0, le_max_right C 0, fun ω i j ↦ (hC ω i j).trans (le_max_left C 0)⟩

/-- The zero matrix family is bounded and measurable. -/
lemma isBoundedMeasurable_zero : IsBoundedMeasurable (0 : Ω → Matrix α β ℝ) :=
  ⟨fun _ _ ↦ measurable_const, 0, fun _ _ _ ↦ by simp⟩

/-- A constant matrix family over finite index types is bounded and measurable. -/
lemma isBoundedMeasurable_const [Finite α] [Finite β] (M : Matrix α β ℝ) :
    IsBoundedMeasurable (fun _ : Ω ↦ M) := by
  have : Fintype α := Fintype.ofFinite α; have : Fintype β := Fintype.ofFinite β
  refine ⟨fun _ _ ↦ measurable_const, ∑ i : α, ∑ j : β, |M i j|, fun _ i j ↦ ?_⟩
  exact (Finset.single_le_sum (f := fun j' ↦ |M i j'|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ j)).trans <| Finset.single_le_sum (f := fun i' ↦ ∑ j' : β, |M i' j'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

/-- Every matrix family over finite types on a finite discrete space is bounded and measurable. -/
lemma isBoundedMeasurable_of_discrete [DiscreteMeasurableSpace Ω] [Finite Ω] [Finite α]
    [Finite β] (M : Ω → Matrix α β ℝ) : IsBoundedMeasurable M := by
  have : Fintype Ω := Fintype.ofFinite Ω; have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  refine ⟨fun _ _ ↦ Measurable.of_discrete, ∑ ω : Ω, ∑ i : α, ∑ j : β, |M ω i j|,
    fun ω i j ↦ ?_⟩
  exact ((Finset.single_le_sum (f := fun j' ↦ |M ω i j'|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ j)).trans <| Finset.single_le_sum (f := fun i' ↦ ∑ j' : β, |M ω i' j'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans <|
    Finset.single_le_sum (f := fun ω' ↦ ∑ i' : α, ∑ j' : β, |M ω' i' j'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ ω)

/-- Pointwise addition preserves `Matrix.IsBoundedMeasurable`. -/
lemma IsBoundedMeasurable.add {M N : Ω → Matrix α β ℝ} (hM : IsBoundedMeasurable M)
    (hN : IsBoundedMeasurable N) : IsBoundedMeasurable (M + N) :=
  let ⟨CM, _, hCM⟩ := hM.exists_abs_le; let ⟨CN, _, hCN⟩ := hN.exists_abs_le
  ⟨fun i j ↦ (hM.measurable_apply i j).add (hN.measurable_apply i j),
    CM + CN, fun ω i j ↦ (abs_add_le _ _).trans (add_le_add (hCM ω i j) (hCN ω i j))⟩

/-- Pointwise negation preserves `Matrix.IsBoundedMeasurable`. -/
lemma IsBoundedMeasurable.neg {M : Ω → Matrix α β ℝ} (hM : IsBoundedMeasurable M) :
    IsBoundedMeasurable (-M) :=
  let ⟨CM, _, hCM⟩ := hM.exists_abs_le
  ⟨fun i j ↦ (hM.measurable_apply i j).neg, CM,
    fun ω i j ↦ by simpa only [Pi.neg_apply, Matrix.neg_apply, abs_neg] using hCM ω i j⟩

/-- Pointwise subtraction preserves `Matrix.IsBoundedMeasurable`. -/
lemma IsBoundedMeasurable.sub {M N : Ω → Matrix α β ℝ} (hM : IsBoundedMeasurable M)
    (hN : IsBoundedMeasurable N) : IsBoundedMeasurable (M - N) := by
  rw [sub_eq_add_neg]; exact hM.add hN.neg

/-- Scalar multiplication preserves `Matrix.IsBoundedMeasurable`. -/
lemma IsBoundedMeasurable.smul {M : Ω → Matrix α β ℝ} (hM : IsBoundedMeasurable M) (c : ℝ) :
    IsBoundedMeasurable (c • M) :=
  let ⟨CM, _, hCM⟩ := hM.exists_abs_le
  ⟨fun i j ↦ (hM.measurable_apply i j).const_smul c, |c| * CM, fun ω i j ↦ by
    rw [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hCM ω i j) (abs_nonneg c)⟩

/-- Pointwise transposition preserves `Matrix.IsBoundedMeasurable`. -/
lemma IsBoundedMeasurable.transpose {M : Ω → Matrix α β ℝ} (hM : IsBoundedMeasurable M) :
    IsBoundedMeasurable (fun ω ↦ (M ω)ᵀ) :=
  ⟨fun i j ↦ hM.measurable_apply j i,
    let ⟨C, _, hC⟩ := hM.exists_abs_le; ⟨C, fun ω i j ↦ hC ω j i⟩⟩

/-- Reindexing rows and columns preserves `Matrix.IsBoundedMeasurable`. -/
lemma IsBoundedMeasurable.submatrix {α' β' : Type*} {M : Ω → Matrix α β ℝ}
    (hM : IsBoundedMeasurable M) (f : α' → α) (g : β' → β) :
    IsBoundedMeasurable (fun ω ↦ (M ω).submatrix f g) :=
  ⟨fun i j ↦ hM.measurable_apply (f i) (g j),
    let ⟨C, hC⟩ := hM.2; ⟨C, fun ω i j ↦ hC ω (f i) (g j)⟩⟩

/-- A bounded measurable matrix family is measurable into `Matrix α β ℝ`. -/
lemma IsBoundedMeasurable.measurable {M : Ω → Matrix α β ℝ} (hM : IsBoundedMeasurable M) :
    Measurable M := Matrix.measurable_iff.mpr hM.1

/-- A vector family $x : \Omega \to \mathbb{R}^n$ is bounded and measurable if every coordinate
is measurable and coordinates are uniformly bounded across $\Omega$ and $n$. -/
def IsBoundedMeasurableVec (x : Ω → n → ℝ) : Prop :=
  (∀ i, Measurable fun ω ↦ x ω i) ∧ ∃ C : ℝ, ∀ ω i, |x ω i| ≤ C

/-- Definitional formula for `Matrix.IsBoundedMeasurableVec`. -/
theorem isBoundedMeasurableVec_def (x : Ω → n → ℝ) :
    IsBoundedMeasurableVec x =
      ((∀ i, Measurable fun ω ↦ x ω i) ∧ ∃ C : ℝ, ∀ ω i, |x ω i| ≤ C) := rfl

/-- Equivalence characterization of `Matrix.IsBoundedMeasurableVec`. -/
lemma isBoundedMeasurableVec_iff (x : Ω → n → ℝ) :
    IsBoundedMeasurableVec x ↔
      (∀ i, Measurable fun ω ↦ x ω i) ∧ ∃ C : ℝ, ∀ ω i, |x ω i| ≤ C := Iff.rfl

/-- Every coordinate of a bounded measurable vector family is measurable. -/
lemma IsBoundedMeasurableVec.measurable_apply {x : Ω → n → ℝ} (hx : IsBoundedMeasurableVec x)
    (i : n) : Measurable fun ω ↦ x ω i := hx.1 i

/-- Every bounded measurable vector family admits a uniform nonnegative coordinate bound. -/
lemma IsBoundedMeasurableVec.exists_abs_le {x : Ω → n → ℝ} (hx : IsBoundedMeasurableVec x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω i, |x ω i| ≤ C :=
  let ⟨C, hC⟩ := hx.2
  ⟨max C 0, le_max_right C 0, fun ω i ↦ (hC ω i).trans (le_max_left C 0)⟩

/-- The zero vector family is bounded and measurable. -/
lemma isBoundedMeasurableVec_zero : IsBoundedMeasurableVec (0 : Ω → n → ℝ) :=
  ⟨fun _ ↦ measurable_const, 0, fun _ _ ↦ by simp⟩

/-- A constant vector family over a finite index type is bounded and measurable. -/
lemma isBoundedMeasurableVec_const [Finite n] (v : n → ℝ) :
    IsBoundedMeasurableVec (fun _ : Ω ↦ v) := by
  have : Fintype n := Fintype.ofFinite n
  exact ⟨fun _ ↦ measurable_const, ∑ i : n, |v i|, fun _ i ↦ Finset.single_le_sum
    (f := fun i' ↦ |v i'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)⟩

/-- Every vector family over finite types on a finite discrete space is bounded and measurable. -/
lemma isBoundedMeasurableVec_of_discrete [DiscreteMeasurableSpace Ω] [Finite Ω] [Finite n]
    (x : Ω → n → ℝ) : IsBoundedMeasurableVec x := by
  have : Fintype Ω := Fintype.ofFinite Ω; have : Fintype n := Fintype.ofFinite n
  refine ⟨fun _ ↦ Measurable.of_discrete, ∑ ω : Ω, ∑ i : n, |x ω i|, fun ω i ↦ ?_⟩
  exact (Finset.single_le_sum (f := fun i' ↦ |x ω i'|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ i)).trans <| Finset.single_le_sum (f := fun ω' ↦ ∑ i' : n, |x ω' i'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ω)

/-- Pointwise addition preserves `Matrix.IsBoundedMeasurableVec`. -/
lemma IsBoundedMeasurableVec.add {x y : Ω → n → ℝ} (hx : IsBoundedMeasurableVec x)
    (hy : IsBoundedMeasurableVec y) : IsBoundedMeasurableVec (x + y) :=
  let ⟨Cx, _, hCx⟩ := hx.exists_abs_le; let ⟨Cy, _, hCy⟩ := hy.exists_abs_le
  ⟨fun i ↦ (hx.measurable_apply i).add (hy.measurable_apply i),
    Cx + Cy, fun ω i ↦ (abs_add_le _ _).trans (add_le_add (hCx ω i) (hCy ω i))⟩

/-- Pointwise negation preserves `Matrix.IsBoundedMeasurableVec`. -/
lemma IsBoundedMeasurableVec.neg {x : Ω → n → ℝ} (hx : IsBoundedMeasurableVec x) :
    IsBoundedMeasurableVec (-x) :=
  let ⟨Cx, _, hCx⟩ := hx.exists_abs_le
  ⟨fun i ↦ (hx.measurable_apply i).neg, Cx,
    fun ω i ↦ by simpa only [Pi.neg_apply, abs_neg] using hCx ω i⟩

/-- Pointwise subtraction preserves `Matrix.IsBoundedMeasurableVec`. -/
lemma IsBoundedMeasurableVec.sub {x y : Ω → n → ℝ} (hx : IsBoundedMeasurableVec x)
    (hy : IsBoundedMeasurableVec y) : IsBoundedMeasurableVec (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

/-- Scalar multiplication preserves `Matrix.IsBoundedMeasurableVec`. -/
lemma IsBoundedMeasurableVec.smul {x : Ω → n → ℝ} (hx : IsBoundedMeasurableVec x) (c : ℝ) :
    IsBoundedMeasurableVec (c • x) :=
  let ⟨Cx, _, hCx⟩ := hx.exists_abs_le
  ⟨fun i ↦ (hx.measurable_apply i).const_smul c, |c| * Cx, fun ω i ↦ by
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hCx ω i) (abs_nonneg c)⟩

/-- A bounded measurable vector family over a finite index set is measurable into `n → ℝ`. -/
lemma IsBoundedMeasurableVec.measurable [Finite n] {x : Ω → n → ℝ}
    (hx : IsBoundedMeasurableVec x) : Measurable x := by
  have : Countable n := inferInstance; exact measurable_pi_iff.mpr hx.1

end Core

section FiniteIndexed
variable {α β m n p Ω : Type*} [MeasurableSpace Ω]

private noncomputable def entryCLM (α β : Type*) [Fintype α] [Fintype β]
    (i : α) (j : β) : Matrix α β ℝ →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

private lemma le_sum_entryCLM [Fintype α] [Fintype β] [DecidableEq β] (i : α) (j : β) :
    ‖entryCLM α β i j‖ ≤ ∑ i' : α, ∑ j' : β, ‖entryCLM α β i' j'‖ :=
  (Finset.single_le_sum (f := fun j' ↦ ‖entryCLM α β i j'‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_univ j)).trans <| Finset.single_le_sum
      (f := fun i' ↦ ∑ j' : β, ‖entryCLM α β i' j'‖)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)

/-- A bounded measurable matrix family over finite index types has uniformly bounded `L2Operator`
norm. -/
lemma IsBoundedMeasurable.exists_norm_le [Fintype α] [Fintype β] [DecidableEq β]
    {M : Ω → Matrix α β ℝ} (hM : IsBoundedMeasurable M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖M ω‖ ≤ C := by
  classical
  obtain ⟨C₀, hC₀, hM_abs⟩ := hM.exists_abs_le
  let W : ℝ := ∑ i : α, ∑ j : β, ‖Matrix.single i j (1 : ℝ)‖
  refine ⟨C₀ * W, mul_nonneg hC₀ (by positivity), fun ω ↦ ?_⟩
  rw [Matrix.matrix_eq_sum_single (M ω)]
  refine (norm_sum_le _ _).trans <|
    (Finset.sum_le_sum (g := fun i ↦ ∑ j : β, C₀ * ‖Matrix.single i j (1 : ℝ)‖) fun i _ ↦
      (norm_sum_le _ _).trans <|
        Finset.sum_le_sum (g := fun j ↦ C₀ * ‖Matrix.single i j (1 : ℝ)‖)
          fun j _ ↦ ?_).trans_eq (by simp_rw [← Finset.mul_sum, W])
  rw [show Matrix.single i j (M ω i j) = (M ω i j) • Matrix.single i j (1 : ℝ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM_abs ω i j) (norm_nonneg _)

/-- Characterization of `Matrix.IsBoundedMeasurable` via measurability and uniform `L2Operator`
norm boundedness. -/
theorem isBoundedMeasurable_iff_norm_le [Fintype α] [Fintype β] [DecidableEq β]
    (M : Ω → Matrix α β ℝ) :
    IsBoundedMeasurable M ↔ Measurable M ∧ ∃ C : ℝ, ∀ ω, ‖M ω‖ ≤ C := by
  refine ⟨fun hM ↦ ⟨hM.measurable, let ⟨C, _, hC⟩ := hM.exists_norm_le; ⟨C, hC⟩⟩, ?_⟩
  rintro ⟨hmeas, C, hC⟩
  refine ⟨fun i j ↦ (Matrix.measurable_apply (i := i) (j := j)).comp hmeas, ?_⟩
  let K : ℝ := ∑ i : α, ∑ j : β, ‖entryCLM α β i j‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  exact ⟨K * max C 0, fun ω i j ↦ ((entryCLM α β i j).le_opNorm (M ω)).trans <|
    mul_le_mul (le_sum_entryCLM i j) ((hC ω).trans (le_max_left C 0)) (norm_nonneg _) hK⟩

/-- Matrix multiplication preserves `Matrix.IsBoundedMeasurable`. -/
lemma IsBoundedMeasurable.mul [Fintype m] {A : Ω → Matrix n m ℝ} {B : Ω → Matrix m p ℝ}
    (hA : IsBoundedMeasurable A) (hB : IsBoundedMeasurable B) :
    IsBoundedMeasurable (fun ω ↦ A ω * B ω) := by
  obtain ⟨CA, hCA0, hCA⟩ := hA.exists_abs_le; obtain ⟨CB, _, hCB⟩ := hB.exists_abs_le
  refine ⟨fun i j ↦ Finset.measurable_sum Finset.univ fun k _ ↦
    (hA.measurable_apply i k).mul (hB.measurable_apply k j),
    (Fintype.card m : ℝ) * (CA * CB), fun ω i j ↦ ?_⟩
  dsimp only; rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum (g := fun _ ↦ CA * CB) fun k _ ↦ ?_).trans_eq (by simp)
  rw [abs_mul]; exact mul_le_mul (hCA ω i k) (hCB ω k j) (abs_nonneg _) hCA0

/-- Natural-number matrix powers preserve `Matrix.IsBoundedMeasurable`. -/
lemma IsBoundedMeasurable.pow [Fintype n] [DecidableEq n] {A : Ω → Matrix n n ℝ}
    (hA : IsBoundedMeasurable A) (k : ℕ) : IsBoundedMeasurable (fun ω ↦ A ω ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using isBoundedMeasurable_const (1 : Matrix n n ℝ)
  | succ k ih => simpa only [pow_succ] using ih.mul hA

/-- Matrix multiplication on a vector preserves bounded measurability. -/
lemma IsBoundedMeasurable.mulVec [Fintype m] {A : Ω → Matrix n m ℝ} {x : Ω → m → ℝ}
    (hA : IsBoundedMeasurable A) (hx : IsBoundedMeasurableVec x) :
    IsBoundedMeasurableVec (fun ω ↦ A ω *ᵥ x ω) := by
  obtain ⟨CA, hCA0, hCA⟩ := hA.exists_abs_le; obtain ⟨Cx, _, hCx⟩ := hx.exists_abs_le
  refine ⟨fun i ↦ Finset.measurable_sum Finset.univ fun k _ ↦
    (hA.measurable_apply i k).mul (hx.measurable_apply k),
    (Fintype.card m : ℝ) * (CA * Cx), fun ω i ↦ ?_⟩
  simp only [Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum (g := fun _ ↦ CA * Cx) fun k _ ↦ ?_).trans_eq (by simp)
  rw [abs_mul]; exact mul_le_mul (hCA ω i k) (hCx ω k) (abs_nonneg _) hCA0

private lemma continuous_exp_matrix [Fintype n] [DecidableEq n] :
    Continuous (NormedSpace.exp : Matrix n n ℝ → Matrix n n ℝ) :=
  continuous_iff_continuousAt.mpr fun X ↦ (NormedSpace.exp_analytic (𝕂 := ℝ) X).continuousAt

private lemma norm_pow_le_one_mul [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) (k : ℕ) :
    ‖M ^ k‖ ≤ max ‖(1 : Matrix n n ℝ)‖ 1 * ‖M‖ ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [le_max_left ‖(1 : Matrix n n ℝ)‖ 1]
  · exact (norm_pow_le' M hk).trans
      (le_mul_of_one_le_left (pow_nonneg (norm_nonneg M) k) (le_max_right _ _))

private lemma norm_exp_le_mul_real_exp [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    ‖NormedSpace.exp M‖ ≤ max ‖(1 : Matrix n n ℝ)‖ 1 * Real.exp ‖M‖ := by
  have hsum_exp : HasSum
      (fun k : ℕ ↦ max ‖(1 : Matrix n n ℝ)‖ 1 * (‖M‖ ^ k / (Nat.factorial k : ℝ)))
      (max ‖(1 : Matrix n n ℝ)‖ 1 * Real.exp ‖M‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖M‖).mul_left
      (max ‖(1 : Matrix n n ℝ)‖ 1)).congr_fun fun k ↦ by rw [smul_eq_mul, div_eq_inv_mul]
  rw [← (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M).tsum_eq, ← hsum_exp.tsum_eq]
  refine (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) M)).trans <|
    Summable.tsum_le_tsum (fun k ↦ ?_) (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) M)
      ((Real.summable_pow_div_factorial ‖M‖).mul_left _)
  rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, div_eq_inv_mul,
    show max ‖(1 : Matrix n n ℝ)‖ 1 * ((Nat.factorial k : ℝ)⁻¹ * ‖M‖ ^ k) =
      (Nat.factorial k : ℝ)⁻¹ * (max ‖(1 : Matrix n n ℝ)‖ 1 * ‖M‖ ^ k) by ring]
  exact mul_le_mul_of_nonneg_left (norm_pow_le_one_mul M k) (by positivity)

/-- Scalar-scaled matrix exponentials preserve `Matrix.IsBoundedMeasurable`. -/
lemma IsBoundedMeasurable.exp_smul [Fintype n] [DecidableEq n] {A : Ω → Matrix n n ℝ}
    (hA : IsBoundedMeasurable A) (t : ℝ) :
    IsBoundedMeasurable (fun ω ↦ NormedSpace.exp (t • A ω)) := by
  obtain ⟨CA, _, hCA⟩ := hA.exists_norm_le
  rw [isBoundedMeasurable_iff_norm_le]
  have hsm : Measurable fun ω ↦ t • A ω :=
    (continuous_const_smul t : Continuous fun X : Matrix n n ℝ ↦ t • X).measurable.comp
      hA.measurable
  refine ⟨continuous_exp_matrix.measurable.comp hsm,
    max ‖(1 : Matrix n n ℝ)‖ 1 * Real.exp (|t| * CA), fun ω ↦ ?_⟩
  refine (norm_exp_le_mul_real_exp (t • A ω)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hCA ω) (abs_nonneg t)

/-- Bounded measurable matrix families over finite types are integrable under any finite measure.
-/
lemma IsBoundedMeasurable.integrable [Fintype α] [Fintype β] [DecidableEq β] {μ : Measure Ω}
    [IsFiniteMeasure μ] {M : Ω → Matrix α β ℝ} (hM : IsBoundedMeasurable M) :
    Integrable M μ :=
  let ⟨C, _, hC⟩ := hM.exists_norm_le
  Integrable.of_bound hM.measurable.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

/-- Bounded measurable vector families over a finite type are integrable under any finite measure.
-/
lemma IsBoundedMeasurableVec.integrable [Fintype n] {μ : Measure Ω} [IsFiniteMeasure μ]
    {x : Ω → n → ℝ} (hx : IsBoundedMeasurableVec x) : Integrable x μ :=
  let ⟨C, hC0, hC⟩ := hx.exists_abs_le
  Integrable.of_bound hx.measurable.aestronglyMeasurable C <| Filter.Eventually.of_forall fun ω ↦
    (pi_norm_le_iff_of_nonneg hC0).mpr fun i ↦ (Real.norm_eq_abs _).trans_le (hC ω i)

end FiniteIndexed

end BoundedMeasurable

/-! ### 2. Ensemble states, averaged trajectories, and ODE uniqueness -/

section EnsembleState

private lemma intervalIntegrable_mulVec_of_intervalIntegrable {n m : Type*} [Fintype n]
    [Fintype m] (B : Matrix n m ℝ) {u : ℝ → m → ℝ} {a b : ℝ}
    (hu : IntervalIntegrable u volume a b) :
    IntervalIntegrable (fun s ↦ B *ᵥ u s) volume a b :=
  ⟨B.mulVecLin.toContinuousLinearMap.integrable_comp hu.1,
    B.mulVecLin.toContinuousLinearMap.integrable_comp hu.2⟩

section Fiberwise
variable {n m Ω : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Parameter-wise linear ensemble state $x(t, \omega)$ solving
$\dot{x}(t, \omega) = A(\omega) x(t, \omega) + B(\omega) u(t)$ with
$x(0, \omega) = \chi_0(\omega)$ via `Matrix.linearVariationOfConstants`. -/
noncomputable def ensembleState (A : Ω → Matrix n n ℝ) (B : Ω → Matrix n m ℝ)
    (χ₀ : Ω → n → ℝ) (u : ℝ → m → ℝ) (t : ℝ) (ω : Ω) : n → ℝ :=
  linearVariationOfConstants (A ω) (fun s ↦ (B ω) *ᵥ u s) 0 (χ₀ ω) t

/-- Defining formula for `Matrix.ensembleState`. -/
theorem ensembleState_def (A : Ω → Matrix n n ℝ) (B : Ω → Matrix n m ℝ) (χ₀ : Ω → n → ℝ)
    (u : ℝ → m → ℝ) (t : ℝ) (ω : Ω) :
    ensembleState A B χ₀ u t ω =
      linearVariationOfConstants (A ω) (fun s ↦ (B ω) *ᵥ u s) 0 (χ₀ ω) t := rfl

@[simp, grind =]
lemma ensembleState_zero_time (A : Ω → Matrix n n ℝ) (B : Ω → Matrix n m ℝ) (χ₀ : Ω → n → ℝ)
    (u : ℝ → m → ℝ) (ω : Ω) : ensembleState A B χ₀ u 0 ω = χ₀ ω :=
  linearVariationOfConstants_self (A ω) (fun s ↦ (B ω) *ᵥ u s) 0 (χ₀ ω)

@[simp, grind =]
lemma ensembleState_zero_control (A : Ω → Matrix n n ℝ) (B : Ω → Matrix n m ℝ) (χ₀ : Ω → n → ℝ)
    (t : ℝ) (ω : Ω) : ensembleState A B χ₀ 0 t ω = NormedSpace.exp (t • A ω) *ᵥ χ₀ ω := by
  have h0 : (fun s : ℝ ↦ (B ω) *ᵥ (0 : ℝ → m → ℝ) s) = 0 := by ext s i; simp
  rw [ensembleState_def, h0, linearVariationOfConstants_zero_forcing, sub_zero]

/-- Explicit Duhamel splitting of `Matrix.ensembleState` into homogeneous and forced parts. -/
theorem ensembleState_eq_homogeneous_add_forced (A : Ω → Matrix n n ℝ) (B : Ω → Matrix n m ℝ)
    (χ₀ : Ω → n → ℝ) (u : ℝ → m → ℝ) (t : ℝ) (ω : Ω) :
    ensembleState A B χ₀ u t ω =
      NormedSpace.exp (t • A ω) *ᵥ χ₀ ω +
        ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A ω) *ᵥ ((B ω) *ᵥ u s) := by
  rw [ensembleState_def, linearVariationOfConstants_def, sub_zero]

/-- Continuity of `t ↦ ensembleState A B χ₀ u t ω` on `[0, T]` for `0 ≤ T` and interval
integrable `u`. -/
theorem continuousOn_ensembleState (A : Ω → Matrix n n ℝ) (B : Ω → Matrix n m ℝ)
    (χ₀ : Ω → n → ℝ) {u : ℝ → m → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu : IntervalIntegrable u volume 0 T) (ω : Ω) :
    ContinuousOn (fun t ↦ ensembleState A B χ₀ u t ω) (Set.Icc 0 T) :=
  continuousOn_linearVariationOfConstants (A ω) (χ₀ ω) hT
    (intervalIntegrable_mulVec_of_intervalIntegrable (B ω) hu)

/-- Integral-equation verification for `Matrix.ensembleState`. -/
theorem integralEq_ensembleState (A : Ω → Matrix n n ℝ) (B : Ω → Matrix n m ℝ) (χ₀ : Ω → n → ℝ)
    {u : ℝ → m → ℝ} {T : ℝ} (hT : 0 ≤ T) (hu : IntervalIntegrable u volume 0 T) (ω : Ω) :
    ∀ t ∈ Set.Icc 0 T,
      ensembleState A B χ₀ u t ω =
        χ₀ ω + ∫ s in (0 : ℝ)..t, (A ω *ᵥ ensembleState A B χ₀ u s ω + B ω *ᵥ u s) :=
  integralEq_linearVariationOfConstants (A ω) (χ₀ ω) hT
    (intervalIntegrable_mulVec_of_intervalIntegrable (B ω) hu)

/-- Uniqueness for fiberwise integral-equation solutions in terms of `Matrix.ensembleState`. -/
theorem ensembleState_eq_of_integralEq {A : Ω → Matrix n n ℝ} {B : Ω → Matrix n m ℝ}
    {u : ℝ → m → ℝ} {x : ℝ → Ω → n → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu : IntervalIntegrable u volume 0 T)
    (hx : ∀ ω, ContinuousOn (fun t ↦ x t ω) (Set.Icc 0 T))
    (hint : ∀ ω, ∀ t ∈ Set.Icc 0 T,
      x t ω = x 0 ω + ∫ s in (0 : ℝ)..t, (A ω *ᵥ x s ω + B ω *ᵥ u s)) :
    ∀ ω, ∀ t ∈ Set.Icc 0 T, x t ω = ensembleState A B (x 0) u t ω := fun ω ↦
  eq_linearVariationOfConstants_of_integralEq hT (hx ω)
    (intervalIntegrable_mulVec_of_intervalIntegrable (B ω) hu) (hint ω)

/-- Uniqueness for fiberwise differential-equation solutions in terms of
`Matrix.ensembleState`. -/
theorem ensembleState_eq_of_hasDerivAt {A : Ω → Matrix n n ℝ} {B : Ω → Matrix n m ℝ}
    {u : ℝ → m → ℝ} {x : ℝ → Ω → n → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu : IntervalIntegrable u volume 0 T)
    (hx : ∀ ω, ContinuousOn (fun t ↦ x t ω) (Set.Icc 0 T))
    (hderiv : ∀ ω, ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s ↦ x s ω) (A ω *ᵥ x t ω + B ω *ᵥ u t) t) :
    ∀ ω, ∀ t ∈ Set.Icc 0 T, x t ω = ensembleState A B (x 0) u t ω := fun ω ↦
  eq_linearVariationOfConstants_of_hasDerivAt hT (hx ω)
    (intervalIntegrable_mulVec_of_intervalIntegrable (B ω) hu) (hderiv ω)

end Fiberwise

section Averaged
variable {n m Ω : Type*} [Fintype n] [DecidableEq n] [Fintype m] [MeasurableSpace Ω]

/-- The $\mu$-averaged ensemble state $\int_\Omega x(t, \omega)\,d\mu(\omega)$ at time $t$. -/
noncomputable def averagedEnsembleState (μ : Measure Ω) (A : Ω → Matrix n n ℝ)
    (B : Ω → Matrix n m ℝ) (χ₀ : Ω → n → ℝ) (u : ℝ → m → ℝ) (t : ℝ) : n → ℝ :=
  ∫ ω, ensembleState A B χ₀ u t ω ∂μ

/-- Defining Bochner integral formula for `Matrix.averagedEnsembleState`. -/
theorem averagedEnsembleState_def (μ : Measure Ω) (A : Ω → Matrix n n ℝ) (B : Ω → Matrix n m ℝ)
    (χ₀ : Ω → n → ℝ) (u : ℝ → m → ℝ) (t : ℝ) :
    averagedEnsembleState μ A B χ₀ u t = ∫ ω, ensembleState A B χ₀ u t ω ∂μ := rfl

@[simp, grind =]
lemma averagedEnsembleState_zero_time (μ : Measure Ω) (A : Ω → Matrix n n ℝ)
    (B : Ω → Matrix n m ℝ) (χ₀ : Ω → n → ℝ) (u : ℝ → m → ℝ) :
    averagedEnsembleState μ A B χ₀ u 0 = ∫ ω, χ₀ ω ∂μ := by simp [averagedEnsembleState_def]

/-- Integral-equation trajectories integrate to `Matrix.averagedEnsembleState`. -/
theorem averagedEnsembleState_eq_of_integralEq (μ : Measure Ω) {A : Ω → Matrix n n ℝ}
    {B : Ω → Matrix n m ℝ} {u : ℝ → m → ℝ} {x : ℝ → Ω → n → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu : IntervalIntegrable u volume 0 T)
    (hx : ∀ ω, ContinuousOn (fun t ↦ x t ω) (Set.Icc 0 T))
    (hint : ∀ ω, ∀ t ∈ Set.Icc 0 T,
      x t ω = x 0 ω + ∫ s in (0 : ℝ)..t, (A ω *ᵥ x s ω + B ω *ᵥ u s)) :
    ∀ t ∈ Set.Icc 0 T, (∫ ω, x t ω ∂μ) = averagedEnsembleState μ A B (x 0) u t := fun t ht ↦
  integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    ensembleState_eq_of_integralEq hT hu hx hint ω t ht)

/-- Differential-equation trajectories integrate to `Matrix.averagedEnsembleState`. -/
theorem averagedEnsembleState_eq_of_hasDerivAt (μ : Measure Ω) {A : Ω → Matrix n n ℝ}
    {B : Ω → Matrix n m ℝ} {u : ℝ → m → ℝ} {x : ℝ → Ω → n → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu : IntervalIntegrable u volume 0 T)
    (hx : ∀ ω, ContinuousOn (fun t ↦ x t ω) (Set.Icc 0 T))
    (hderiv : ∀ ω, ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s ↦ x s ω) (A ω *ᵥ x t ω + B ω *ᵥ u t) t) :
    ∀ t ∈ Set.Icc 0 T, (∫ ω, x t ω ∂μ) = averagedEnsembleState μ A B (x 0) u t := fun t ht ↦
  integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    ensembleState_eq_of_hasDerivAt hT hu hx hderiv ω t ht)

private lemma integrable_forced_ensemble_prod (μ : Measure Ω) [IsFiniteMeasure μ]
    {A : Ω → Matrix n n ℝ} {B : Ω → Matrix n m ℝ} (hA : IsBoundedMeasurable A)
    (hB : IsBoundedMeasurable B) {u : ℝ → m → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu : IntervalIntegrable u volume 0 T) :
    Integrable
      (fun p : Ω × ℝ ↦ NormedSpace.exp ((T - p.2) • A p.1) *ᵥ ((B p.1) *ᵥ u p.2))
      (μ.prod (volume.restrict (Set.Ioc 0 T))) := by
  classical
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hu_intOn : Integrable u ν := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hu
  have hK_meas : Measurable
      (fun p : Ω × ℝ ↦ NormedSpace.exp ((T - p.2) • A p.1) * B p.1) :=
    (continuous_fst.matrix_mul continuous_snd).measurable.comp
      ((continuous_exp_matrix.measurable.comp (continuous_smul.measurable.comp
        ((measurable_const.sub measurable_snd).prodMk
          (hA.measurable.comp measurable_fst)))).prodMk (hB.measurable.comp measurable_fst))
  have hF_meas : AEStronglyMeasurable
      (fun p : Ω × ℝ ↦ NormedSpace.exp ((T - p.2) • A p.1) *ᵥ ((B p.1) *ᵥ u p.2))
      (μ.prod ν) := by
    rw [show (fun p : Ω × ℝ ↦ NormedSpace.exp ((T - p.2) • A p.1) *ᵥ ((B p.1) *ᵥ u p.2)) =
        fun p : Ω × ℝ ↦ (NormedSpace.exp ((T - p.2) • A p.1) * B p.1) *ᵥ u p.2 from
      by ext p i; rw [mulVec_mulVec]]
    exact (continuous_fst.matrix_mulVec continuous_snd).comp_aestronglyMeasurable
      (hK_meas.aestronglyMeasurable.prodMk hu_intOn.aestronglyMeasurable.comp_snd)
  obtain ⟨CA, _, hCA⟩ := hA.exists_norm_le; obtain ⟨CB, _, hCB⟩ := hB.exists_norm_le
  let C_mat : ℝ := max ‖(1 : Matrix n n ℝ)‖ 1 * Real.exp (T * CA) * CB
  let K_entry : ℝ := ∑ i : n, ∑ j : m, ‖entryCLM n m i j‖
  let C_tot : ℝ := (Fintype.card m : ℝ) * (K_entry * C_mat)
  have hK_entry0 : 0 ≤ K_entry :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ((integrable_const C_tot).mul_prod hu_intOn.norm).mono' hF_meas ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
    with p hp
  have hTs_le : |T - p.2| ≤ T := by rw [abs_of_nonneg (sub_nonneg.mpr hp.2)]; linarith [hp.1]
  have hM_norm : ‖NormedSpace.exp ((T - p.2) • A p.1) * B p.1‖ ≤ C_mat :=
    (l2_opNorm_mul _ _).trans <| mul_le_mul ((norm_exp_le_mul_real_exp _).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <| by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hTs_le (hCA p.1) (norm_nonneg _) hT) (by positivity)))
      (hCB p.1) (norm_nonneg _) (by positivity)
  have hM_entry : ∀ i j,
      |(NormedSpace.exp ((T - p.2) • A p.1) * B p.1) i j| ≤ K_entry * C_mat := fun i j ↦
    ((entryCLM n m i j).le_opNorm _).trans
      (mul_le_mul (le_sum_entryCLM i j) hM_norm (norm_nonneg _) hK_entry0)
  rw [mulVec_mulVec]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum (g := fun _ ↦ (K_entry * C_mat) * ‖u p.2‖) fun j _ ↦ ?_).trans_eq
      (by simp [C_tot, mul_assoc])
  rw [abs_mul]
  exact mul_le_mul (hM_entry i j)
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (u p.2) j))
    (abs_nonneg _) (by positivity)

private lemma integrable_forced_ensemble_param (μ : Measure Ω) [IsFiniteMeasure μ]
    {A : Ω → Matrix n n ℝ} {B : Ω → Matrix n m ℝ} (hA : IsBoundedMeasurable A)
    (hB : IsBoundedMeasurable B) {u : ℝ → m → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu : IntervalIntegrable u volume 0 T) :
    Integrable
      (fun ω ↦ ∫ s in (0 : ℝ)..T, NormedSpace.exp ((T - s) • A ω) *ᵥ ((B ω) *ᵥ u s)) μ := by
  refine (integrable_forced_ensemble_prod μ hA hB hT hu).integral_prod_left.congr
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [intervalIntegral.integral_of_le hT]

/-- Decomposition of `Matrix.averagedEnsembleState` into averaged homogeneous flow and averaged
forced response when $A, B, \chi_0$ are bounded measurable and $u$ is interval integrable on
$[0, T]$ ($T \ge 0$). -/
theorem averagedEnsembleState_eq_homogeneous_add_forced (μ : Measure Ω) [IsFiniteMeasure μ]
    {A : Ω → Matrix n n ℝ} {B : Ω → Matrix n m ℝ} {χ₀ : Ω → n → ℝ}
    (hA : IsBoundedMeasurable A) (hB : IsBoundedMeasurable B) (hχ₀ : IsBoundedMeasurableVec χ₀)
    {u : ℝ → m → ℝ} {T : ℝ} (hT : 0 ≤ T) (hu : IntervalIntegrable u volume 0 T) :
    averagedEnsembleState μ A B χ₀ u T =
      (∫ ω, NormedSpace.exp (T • A ω) *ᵥ χ₀ ω ∂μ) +
        ∫ ω, (∫ s in (0 : ℝ)..T, NormedSpace.exp ((T - s) • A ω) *ᵥ ((B ω) *ᵥ u s)) ∂μ := by
  have hhom := ((hA.exp_smul T).mulVec hχ₀).integrable (μ := μ)
  have hfor := integrable_forced_ensemble_param μ hA hB hT hu
  simpa only [averagedEnsembleState_def, ensembleState_eq_homogeneous_add_forced] using
    integral_add hhom hfor

end Averaged

end EnsembleState

/-! ### 3. Averaged controllability, blocks, kernel power series, and averaged Gramian -/

section AveragedControllabilityDefs

section DefProp
variable {n m Ω : Type*} [Fintype n] [DecidableEq n] [Fintype m] [MeasurableSpace Ω]

/-- A linear ensemble $(A, B)$ over $(\Omega, \mu)$ is **averaged controllable** if for every
bounded measurable $\chi_0 : \Omega \to \mathbb{R}^n$, target $x^\star \in \mathbb{R}^n$, and
$T > 0$, there is a locally integrable shared control $u : \mathbb{R} \to \mathbb{R}^m$ steering
the $\mu$-averaged ensemble state at time $T$ to $x^\star$. -/
def IsAveragedControllable (μ : Measure Ω) (A : Ω → Matrix n n ℝ) (B : Ω → Matrix n m ℝ) :
    Prop :=
  ∀ χ₀ : Ω → n → ℝ, IsBoundedMeasurableVec χ₀ → ∀ xStar : n → ℝ, ∀ T : ℝ, 0 < T →
    ∃ u : ℝ → m → ℝ, (∀ T' : ℝ, 0 < T' → IntervalIntegrable u volume 0 T') ∧
      averagedEnsembleState μ A B χ₀ u T = xStar

/-- Defining formula for `Matrix.IsAveragedControllable`. -/
theorem isAveragedControllable_def (μ : Measure Ω) (A : Ω → Matrix n n ℝ)
    (B : Ω → Matrix n m ℝ) :
    IsAveragedControllable μ A B =
      (∀ χ₀ : Ω → n → ℝ, IsBoundedMeasurableVec χ₀ → ∀ xStar : n → ℝ, ∀ T : ℝ, 0 < T →
        ∃ u : ℝ → m → ℝ, (∀ T' : ℝ, 0 < T' → IntervalIntegrable u volume 0 T') ∧
          averagedEnsembleState μ A B χ₀ u T = xStar) := rfl

/-- Equivalence characterization of `Matrix.IsAveragedControllable`. -/
lemma isAveragedControllable_iff (μ : Measure Ω) (A : Ω → Matrix n n ℝ)
    (B : Ω → Matrix n m ℝ) :
    IsAveragedControllable μ A B ↔
      ∀ χ₀ : Ω → n → ℝ, IsBoundedMeasurableVec χ₀ → ∀ xStar : n → ℝ, ∀ T : ℝ, 0 < T →
        ∃ u : ℝ → m → ℝ, (∀ T' : ℝ, 0 < T' → IntervalIntegrable u volume 0 T') ∧
          averagedEnsembleState μ A B χ₀ u T = xStar := Iff.rfl

end DefProp

section KernelAndGramian
variable {n m Ω : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [MeasurableSpace Ω]

/-- The $k$-th averaged controllability block
$K_k = \int_\Omega A(\omega)^k B(\omega)\,d\mu(\omega) \in M_{n \times m}(\mathbb{R})$. -/
noncomputable def averagedControllabilityBlock (μ : Measure Ω) (A : Ω → Matrix n n ℝ)
    (B : Ω → Matrix n m ℝ) (k : ℕ) : Matrix n m ℝ :=
  ∫ ω, A ω ^ k * B ω ∂μ

/-- Defining Bochner integral formula for `Matrix.averagedControllabilityBlock`. -/
theorem averagedControllabilityBlock_def (μ : Measure Ω) (A : Ω → Matrix n n ℝ)
    (B : Ω → Matrix n m ℝ) (k : ℕ) :
    averagedControllabilityBlock μ A B k = ∫ ω, A ω ^ k * B ω ∂μ := rfl

/-- Entrywise evaluation of `Matrix.averagedControllabilityBlock`. -/
theorem averagedControllabilityBlock_apply (μ : Measure Ω) [IsFiniteMeasure μ]
    {A : Ω → Matrix n n ℝ} {B : Ω → Matrix n m ℝ}
    (hA : IsBoundedMeasurable A) (hB : IsBoundedMeasurable B) (k : ℕ) (i : n) (j : m) :
    averagedControllabilityBlock μ A B k i j = ∫ ω, (A ω ^ k * B ω) i j ∂μ :=
  ((entryCLM n m i j).integral_comp_comm ((hA.pow k).mul hB).integrable).symm

/-- Column $p = (k, j) \in \mathbb{N} \times m$ of the averaged controllability block sequence. -/
noncomputable def averagedControllabilityCol (μ : Measure Ω) (A : Ω → Matrix n n ℝ)
    (B : Ω → Matrix n m ℝ) (p : ℕ × m) : n → ℝ :=
  (averagedControllabilityBlock μ A B p.1).col p.2

/-- Defining formula for `Matrix.averagedControllabilityCol`. -/
theorem averagedControllabilityCol_def (μ : Measure Ω) (A : Ω → Matrix n n ℝ)
    (B : Ω → Matrix n m ℝ) (p : ℕ × m) :
    averagedControllabilityCol μ A B p = (averagedControllabilityBlock μ A B p.1).col p.2 := rfl

@[simp, grind =]
lemma averagedControllabilityCol_apply (μ : Measure Ω) (A : Ω → Matrix n n ℝ)
    (B : Ω → Matrix n m ℝ) (p : ℕ × m) (i : n) :
    averagedControllabilityCol μ A B p i = averagedControllabilityBlock μ A B p.1 i p.2 := rfl

/-- The averaged impulse-response matrix kernel
$M(t) = \int_\Omega e^{t A(\omega)} B(\omega)\,d\mu(\omega) \in M_{n \times m}(\mathbb{R})$. -/
noncomputable def averagedKernel (μ : Measure Ω) (A : Ω → Matrix n n ℝ)
    (B : Ω → Matrix n m ℝ) (t : ℝ) : Matrix n m ℝ :=
  ∫ ω, NormedSpace.exp (t • A ω) * B ω ∂μ

/-- Defining Bochner integral formula for `Matrix.averagedKernel`. -/
theorem averagedKernel_def (μ : Measure Ω) (A : Ω → Matrix n n ℝ) (B : Ω → Matrix n m ℝ)
    (t : ℝ) : averagedKernel μ A B t = ∫ ω, NormedSpace.exp (t • A ω) * B ω ∂μ := rfl

@[simp, grind =]
lemma averagedKernel_zero (μ : Measure Ω) (A : Ω → Matrix n n ℝ) (B : Ω → Matrix n m ℝ) :
    averagedKernel μ A B 0 = averagedControllabilityBlock μ A B 0 := by
  simp [averagedKernel_def, averagedControllabilityBlock_def]

private lemma norm_pow_mul_le {A : Matrix n n ℝ} {B : Matrix n m ℝ} {CA CB : ℝ}
    (hCA0 : 0 ≤ CA) (hA : ‖A‖ ≤ CA) (hB : ‖B‖ ≤ CB) (k : ℕ) :
    ‖A ^ k * B‖ ≤ max ‖(1 : Matrix n n ℝ)‖ 1 * CB * CA ^ k := by
  refine (l2_opNorm_mul _ _).trans ?_
  have hpow : ‖A ^ k‖ ≤ max ‖(1 : Matrix n n ℝ)‖ 1 * CA ^ k :=
    (norm_pow_le_one_mul A k).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hA k) (by positivity))
  calc
    ‖A ^ k‖ * ‖B‖ ≤ (max ‖(1 : Matrix n n ℝ)‖ 1 * CA ^ k) * CB :=
      mul_le_mul hpow hB (norm_nonneg _) (mul_nonneg (by positivity) (pow_nonneg hCA0 k))
    _ = max ‖(1 : Matrix n n ℝ)‖ 1 * CB * CA ^ k := by ring

private lemma hasSum_averagedControllabilityBlock_eq_averagedKernel_l2 (μ : Measure Ω)
    [IsFiniteMeasure μ] {A : Ω → Matrix n n ℝ} {B : Ω → Matrix n m ℝ}
    (hA : IsBoundedMeasurable A) (hB : IsBoundedMeasurable B) (t : ℝ) :
    @HasSum (Matrix n m ℝ) ℕ Matrix.instL2OpNormedAddCommGroup.toAddCommMonoid
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (fun k : ℕ ↦ (t ^ k / (Nat.factorial k : ℝ)) • averagedControllabilityBlock μ A B k)
      (averagedKernel μ A B t) (SummationFilter.unconditional ℕ) := by
  let F : ℕ → Ω → Matrix n m ℝ := fun k ω ↦ (t ^ k / (Nat.factorial k : ℝ)) • (A ω ^ k * B ω)
  have hF_int : ∀ k : ℕ, Integrable (F k) μ := fun k ↦
    (((hA.pow k).mul hB).smul (t ^ k / (Nat.factorial k : ℝ))).integrable
  obtain ⟨CA, hCA0, hCA⟩ := hA.exists_norm_le; obtain ⟨CB, _, hCB⟩ := hB.exists_norm_le
  let M₀ : ℝ := max ‖(1 : Matrix n n ℝ)‖ 1
  have hF_norm_le : ∀ k : ℕ, ∀ ω : Ω,
      ‖F k ω‖ ≤ (M₀ * CB) * ((|t| * CA) ^ k / (Nat.factorial k : ℝ)) := fun k ω ↦ by
    dsimp [F]
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast,
      show (M₀ * CB) * ((|t| * CA) ^ k / (Nat.factorial k : ℝ)) =
        (|t| ^ k / (Nat.factorial k : ℝ)) * (M₀ * CB * CA ^ k) by rw [mul_pow]; ring]
    exact mul_le_mul_of_nonneg_left (norm_pow_mul_le hCA0 (hCA ω) (hCB ω) k) (by positivity)
  have hF_sum : Summable fun k : ℕ ↦ ∫ ω, ‖F k ω‖ ∂μ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ (integral_mono (hF_int k).norm (integrable_const _) (hF_norm_le k)).trans_eq
        (by rw [integral_const, smul_eq_mul]; ring))
      ((Real.summable_pow_div_factorial (|t| * CA)).mul_left (μ.real Set.univ * (M₀ * CB)))
  have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hpt : ∀ ω : Ω, (∑' k : ℕ, F k ω) = NormedSpace.exp (t • A ω) * B ω := fun ω ↦ by
    let mulB : Matrix n n ℝ →L[ℝ] Matrix n m ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ X * B ω
        map_add' := fun X Y ↦ Matrix.add_mul X Y (B ω)
        map_smul' := fun c X ↦ Matrix.smul_mul c X (B ω) }
    have hmap : HasSum (fun k : ℕ ↦ F k ω) (NormedSpace.exp (t • A ω) * B ω) := by
      refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A ω)).map mulB
        mulB.continuous).congr_fun fun k ↦ ?_
      change F k ω = ((Nat.factorial k : ℝ)⁻¹ • (t • A ω) ^ k) * B ω
      dsimp [F]; rw [smul_pow, smul_smul, Matrix.smul_mul, div_eq_inv_mul]
    exact hmap.tsum_eq
  simp_rw [hpt] at hswap
  refine hswap.congr_fun fun k ↦ ?_
  dsimp [F]; rw [integral_smul, averagedControllabilityBlock_def]

/-- Norm-convergent Taylor series expansion of `Matrix.averagedKernel` in terms of the averaged
controllability blocks:
$M(t) = \sum_{k=0}^\infty \frac{t^k}{k!}\,K_k$ for every $t \in \mathbb{R}$. -/
theorem hasSum_averagedControllabilityBlock_eq_averagedKernel (μ : Measure Ω) [IsFiniteMeasure μ]
    {A : Ω → Matrix n n ℝ} {B : Ω → Matrix n m ℝ}
    (hA : IsBoundedMeasurable A) (hB : IsBoundedMeasurable B) (t : ℝ) :
    HasSum (fun k : ℕ ↦ (t ^ k / (Nat.factorial k : ℝ)) • averagedControllabilityBlock μ A B k)
      (averagedKernel μ A B t) := by
  have hl2 := hasSum_averagedControllabilityBlock_eq_averagedKernel_l2 μ hA hB t
  exact Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦
    hl2.map (entryCLM n m i j).toAddMonoidHom (entryCLM n m i j).continuous

/-- Power-series representation on the entire real line (`radius = ⊤`) for
`Matrix.averagedKernel`. -/
theorem hasFPowerSeriesOnBall_averagedKernel (μ : Measure Ω) [IsFiniteMeasure μ]
    {A : Ω → Matrix n n ℝ} {B : Ω → Matrix n m ℝ}
    (hA : IsBoundedMeasurable A) (hB : IsBoundedMeasurable B) :
    HasFPowerSeriesOnBall (averagedKernel μ A B)
      (fun k : ℕ ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin k)
        ((Nat.factorial k : ℝ)⁻¹ • averagedControllabilityBlock μ A B k))
      0 ⊤ := by
  let p : FormalMultilinearSeries ℝ ℝ (Matrix n m ℝ) :=
    fun k : ℕ ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin k)
      ((Nat.factorial k : ℝ)⁻¹ • averagedControllabilityBlock μ A B k)
  obtain ⟨CA, hCA0, hCA⟩ := hA.exists_norm_le; obtain ⟨CB, _, hCB⟩ := hB.exists_norm_le
  let M₀ : ℝ := max ‖(1 : Matrix n n ℝ)‖ 1
  have hp_norm : ∀ k : ℕ,
      ‖p k‖ ≤ (μ.real Set.univ * (M₀ * CB)) * (CA ^ k / (Nat.factorial k : ℝ)) := by
    intro k; dsimp [p]
    rw [ContinuousMultilinearMap.norm_mkPiRing, norm_smul, Real.norm_eq_abs, abs_inv,
      Nat.abs_cast, averagedControllabilityBlock_def,
      show (μ.real Set.univ * (M₀ * CB)) * (CA ^ k / (Nat.factorial k : ℝ)) =
        (Nat.factorial k : ℝ)⁻¹ * (μ.real Set.univ * (M₀ * CB * CA ^ k)) by
          rw [div_eq_inv_mul]; ring]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (by positivity)
    exact (integral_mono ((hA.pow k).mul hB).integrable.norm (integrable_const _)
      fun ω ↦ norm_pow_mul_le hCA0 (hCA ω) (hCB ω) k).trans_eq
      (by rw [integral_const, smul_eq_mul])
  have hradius : ⊤ ≤ p.radius := by
    refine (p.radius_eq_top_of_summable_norm fun r ↦ ?_).ge
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _))
      (fun k ↦ (mul_le_mul_of_nonneg_right (hp_norm k) (pow_nonneg r.coe_nonneg k)).trans_eq
        (by rw [mul_pow]; ring))
      ((Real.summable_pow_div_factorial (CA * (r : ℝ))).mul_left (μ.real Set.univ * (M₀ * CB)))
  refine ⟨hradius, ENNReal.zero_lt_top, fun {t} _ ↦ ?_⟩
  rw [zero_add]
  refine (hasSum_averagedControllabilityBlock_eq_averagedKernel_l2 μ hA hB t).congr_fun fun k ↦ ?_
  simp only [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_smul, div_eq_mul_inv]

/-- Global real-analyticity of `Matrix.averagedKernel`. -/
theorem analyticOnNhd_averagedKernel (μ : Measure Ω) [IsFiniteMeasure μ]
    {A : Ω → Matrix n n ℝ} {B : Ω → Matrix n m ℝ}
    (hA : IsBoundedMeasurable A) (hB : IsBoundedMeasurable B) :
    AnalyticOnNhd ℝ (averagedKernel μ A B) Set.univ := by
  simpa only [Metric.eball_top_eq_univ] using
    (hasFPowerSeriesOnBall_averagedKernel μ hA hB).analyticOnNhd

/-- Smoothness (`ContDiff ℝ k` for every $k \in \mathbb{N}\cup\{\infty,\omega\}$) of
`Matrix.averagedKernel`. -/
theorem contDiff_averagedKernel (μ : Measure Ω) [IsFiniteMeasure μ]
    {A : Ω → Matrix n n ℝ} {B : Ω → Matrix n m ℝ}
    (hA : IsBoundedMeasurable A) (hB : IsBoundedMeasurable B) (k : WithTop ℕ∞) :
    ContDiff ℝ k (averagedKernel μ A B) :=
  (analyticOnNhd_averagedKernel μ hA hB).contDiff

/-- Continuity of `Matrix.averagedKernel` on $\mathbb{R}$. -/
theorem continuous_averagedKernel (μ : Measure Ω) [IsFiniteMeasure μ]
    {A : Ω → Matrix n n ℝ} {B : Ω → Matrix n m ℝ}
    (hA : IsBoundedMeasurable A) (hB : IsBoundedMeasurable B) :
    Continuous (averagedKernel μ A B) :=
  (contDiff_averagedKernel μ hA hB 0).continuous

/-- The $k$-th derivative of `Matrix.averagedKernel` at $t = 0$ equals
`Matrix.averagedControllabilityBlock μ A B k`. -/
theorem iteratedDeriv_averagedKernel_zero (μ : Measure Ω) [IsFiniteMeasure μ]
    {A : Ω → Matrix n n ℝ} {B : Ω → Matrix n m ℝ}
    (hA : IsBoundedMeasurable A) (hB : IsBoundedMeasurable B) (k : ℕ) :
    iteratedDeriv k (averagedKernel μ A B) 0 = averagedControllabilityBlock μ A B k := by
  have hfact := (hasFPowerSeriesOnBall_averagedKernel μ hA hB).factorial_smul (1 : ℝ) k
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hfact
  rw [← hfact]
  simp only [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, one_pow, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [one_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_smul]

/-- Fubini representation of `Matrix.averagedEnsembleState` via `Matrix.averagedKernel`:
for $T \ge 0$ and interval-integrable control $u$,
$\int_\Omega x(T, \omega)\,d\mu(\omega) =
\int_\Omega e^{T A(\omega)} \chi_0(\omega)\,d\mu(\omega) + \int_0^T M(T - s) u(s)\,ds$. -/
theorem averagedEnsembleState_eq_averagedKernel_integral (μ : Measure Ω) [IsFiniteMeasure μ]
    {A : Ω → Matrix n n ℝ} {B : Ω → Matrix n m ℝ} {χ₀ : Ω → n → ℝ}
    (hA : IsBoundedMeasurable A) (hB : IsBoundedMeasurable B) (hχ₀ : IsBoundedMeasurableVec χ₀)
    {u : ℝ → m → ℝ} {T : ℝ} (hT : 0 ≤ T) (hu : IntervalIntegrable u volume 0 T) :
    averagedEnsembleState μ A B χ₀ u T =
      (∫ ω, NormedSpace.exp (T • A ω) *ᵥ χ₀ ω ∂μ) +
        ∫ s in (0 : ℝ)..T, averagedKernel μ A B (T - s) *ᵥ u s := by
  rw [averagedEnsembleState_eq_homogeneous_add_forced μ hA hB hχ₀ hT hu]
  congr 1
  have hprod : Integrable
      (Function.uncurry fun ω s ↦ NormedSpace.exp ((T - s) • A ω) *ᵥ ((B ω) *ᵥ u s))
      (μ.prod (volume.restrict (Set.Ioc 0 T))) :=
    integrable_forced_ensemble_prod μ hA hB hT hu
  rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ intervalIntegral.integral_of_le hT),
    MeasureTheory.integral_integral_swap hprod, intervalIntegral.integral_of_le hT]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  let evalU : Matrix n m ℝ →L[ℝ] (n → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M *ᵥ u s
      map_add' := fun M₁ M₂ ↦ add_mulVec M₁ M₂ (u s)
      map_smul' := fun c M ↦ smul_mulVec c M (u s) }
  have hint := ((hA.exp_smul (T - s)).mul hB).integrable (μ := μ)
  simpa only [evalU, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, mulVec_mulVec, averagedKernel_def] using evalU.integral_comp_comm hint

/-- The averaged controllability Gramian on $[0, T]$:
$W_\mu(T) = \int_0^T M(\tau) M(\tau)^\top\,d\tau \in M_n(\mathbb{R})$. -/
noncomputable def averagedControllabilityGramian (μ : Measure Ω) (A : Ω → Matrix n n ℝ)
    (B : Ω → Matrix n m ℝ) (T : ℝ) : Matrix n n ℝ :=
  ∫ τ in (0 : ℝ)..T, averagedKernel μ A B τ * (averagedKernel μ A B τ)ᵀ

/-- Defining integral formula for `Matrix.averagedControllabilityGramian`. -/
theorem averagedControllabilityGramian_def (μ : Measure Ω) (A : Ω → Matrix n n ℝ)
    (B : Ω → Matrix n m ℝ) (T : ℝ) :
    averagedControllabilityGramian μ A B T =
      ∫ τ in (0 : ℝ)..T, averagedKernel μ A B τ * (averagedKernel μ A B τ)ᵀ := rfl

@[simp, grind =]
lemma averagedControllabilityGramian_self (μ : Measure Ω) (A : Ω → Matrix n n ℝ)
    (B : Ω → Matrix n m ℝ) :
    averagedControllabilityGramian μ A B 0 = 0 := by simp [averagedControllabilityGramian]

private noncomputable def transposeLinearIsometry' : Matrix n n ℝ →ₗᵢ[ℝ] Matrix n n ℝ where
  toLinearMap := (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap
  norm_map' M := by
    change ‖Mᵀ‖ = ‖M‖
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

@[simp]
lemma transpose_averagedControllabilityGramian (μ : Measure Ω) (A : Ω → Matrix n n ℝ)
    (B : Ω → Matrix n m ℝ) (T : ℝ) :
    (averagedControllabilityGramian μ A B T)ᵀ = averagedControllabilityGramian μ A B T := by
  change transposeLinearIsometry' (averagedControllabilityGramian μ A B T) = _
  rw [averagedControllabilityGramian_def, ← transposeLinearIsometry'.intervalIntegral_comp_comm]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  change (averagedKernel μ A B τ * (averagedKernel μ A B τ)ᵀ)ᵀ = _
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The averaged controllability Gramian is symmetric. -/
theorem isSymm_averagedControllabilityGramian (μ : Measure Ω) (A : Ω → Matrix n n ℝ)
    (B : Ω → Matrix n m ℝ) (T : ℝ) :
    (averagedControllabilityGramian μ A B T).IsSymm :=
  transpose_averagedControllabilityGramian μ A B T

private lemma continuous_averagedKernel_mul_transpose (μ : Measure Ω) [IsFiniteMeasure μ]
    {A : Ω → Matrix n n ℝ} {B : Ω → Matrix n m ℝ}
    (hA : IsBoundedMeasurable A) (hB : IsBoundedMeasurable B) :
    Continuous fun τ : ℝ ↦ averagedKernel μ A B τ * (averagedKernel μ A B τ)ᵀ :=
  (continuous_averagedKernel μ hA hB).matrix_mul
    (continuous_averagedKernel μ hA hB).matrix_transpose

/-- Quadratic form identity for `Matrix.averagedControllabilityGramian`:
$y \cdot (W_\mu(T) y) = \int_0^T \|M(\tau)^\top y\|_2^2\,d\tau$. -/
theorem dotProduct_averagedControllabilityGramian_mulVec (μ : Measure Ω) [IsFiniteMeasure μ]
    {A : Ω → Matrix n n ℝ} {B : Ω → Matrix n m ℝ}
    (hA : IsBoundedMeasurable A) (hB : IsBoundedMeasurable B) (T : ℝ) (y : n → ℝ) :
    y ⬝ᵥ (averagedControllabilityGramian μ A B T *ᵥ y) =
      ∫ τ in (0 : ℝ)..T,
        ((averagedKernel μ A B τ)ᵀ *ᵥ y) ⬝ᵥ ((averagedKernel μ A B τ)ᵀ *ᵥ y) := by
  let q : Matrix n n ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ y ⬝ᵥ (M *ᵥ y)
      map_add' := fun M₁ M₂ ↦ by rw [add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [smul_mulVec, dotProduct_smul] }
  have hint : IntervalIntegrable
      (fun τ : ℝ ↦ averagedKernel μ A B τ * (averagedKernel μ A B τ)ᵀ) volume 0 T :=
    (continuous_averagedKernel_mul_transpose μ hA hB).intervalIntegrable 0 T
  change q (averagedControllabilityGramian μ A B T) = _
  rw [averagedControllabilityGramian_def, ← q.intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  change y ⬝ᵥ ((averagedKernel μ A B τ * (averagedKernel μ A B τ)ᵀ) *ᵥ y) = _
  rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec, dotProduct_comm]

/-- For $T \ge 0$, `Matrix.averagedControllabilityGramian` is positive semidefinite. -/
theorem posSemidef_averagedControllabilityGramian (μ : Measure Ω) [IsFiniteMeasure μ]
    {A : Ω → Matrix n n ℝ} {B : Ω → Matrix n m ℝ}
    (hA : IsBoundedMeasurable A) (hB : IsBoundedMeasurable B) {T : ℝ} (hT : 0 ≤ T) :
    (averagedControllabilityGramian μ A B T).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isSymm_averagedControllabilityGramian μ A B T, fun y ↦ ?_⟩
  rw [star_trivial, dotProduct_averagedControllabilityGramian_mulVec μ hA hB T y]
  exact intervalIntegral.integral_nonneg hT fun _ _ ↦ dotProduct_self_nonneg _

end KernelAndGramian

end AveragedControllabilityDefs

/-! ### 4. Zuazua's averaged controllability characterizations and Gramian steering -/

section ZuazuaCharacterization
variable {n m Ω : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [MeasurableSpace Ω]

private lemma continuous_averagedKernel_transpose_mulVec (μ : Measure Ω) [IsFiniteMeasure μ]
    {A : Ω → Matrix n n ℝ} {B : Ω → Matrix n m ℝ}
    (hA : IsBoundedMeasurable A) (hB : IsBoundedMeasurable B) (η : n → ℝ) :
    Continuous fun τ : ℝ ↦ (averagedKernel μ A B τ)ᵀ *ᵥ η :=
  (continuous_averagedKernel μ hA hB).matrix_transpose.matrix_mulVec continuous_const

/-- Explicit continuous Gramian steering law: when `averagedControllabilityGramian μ A B T` is
positive definite for $T > 0$, the control
$u(s) = M(T - s)^\top W_\mu(T)^{-1}(x^\star - \int_\Omega e^{T A(\omega)} \chi_0(\omega)\,d\mu)$
is continuous on $\mathbb{R}$ and steers the $\mu$-averaged ensemble state at time $T$ to
$x^\star$. -/
theorem averagedEnsembleState_gramianSteeringControl (μ : Measure Ω) [IsFiniteMeasure μ]
    {A : Ω → Matrix n n ℝ} {B : Ω → Matrix n m ℝ} {χ₀ : Ω → n → ℝ}
    (hA : IsBoundedMeasurable A) (hB : IsBoundedMeasurable B) (hχ₀ : IsBoundedMeasurableVec χ₀)
    {T : ℝ} (hT : 0 < T) (hW : (averagedControllabilityGramian μ A B T).PosDef)
    (xStar : n → ℝ) :
    let W := averagedControllabilityGramian μ A B T
    let η : n → ℝ := W⁻¹ *ᵥ (xStar - ∫ ω, NormedSpace.exp (T • A ω) *ᵥ χ₀ ω ∂μ)
    let u : ℝ → m → ℝ := fun s ↦ (averagedKernel μ A B (T - s))ᵀ *ᵥ η
    Continuous u ∧ averagedEnsembleState μ A B χ₀ u T = xStar := by
  intro W η u
  have hu_cont : Continuous u :=
    (continuous_averagedKernel_transpose_mulVec μ hA hB η).comp
      (continuous_const.sub continuous_id)
  refine ⟨hu_cont, ?_⟩
  rw [averagedEnsembleState_eq_averagedKernel_integral μ hA hB hχ₀ hT.le
    (hu_cont.intervalIntegrable 0 T)]
  let eval_η : Matrix n n ℝ →L[ℝ] (n → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M *ᵥ η
      map_add' := fun M₁ M₂ ↦ add_mulVec M₁ M₂ η
      map_smul' := fun c M ↦ smul_mulVec c M η }
  have hint_W : IntervalIntegrable
      (fun τ : ℝ ↦ averagedKernel μ A B τ * (averagedKernel μ A B τ)ᵀ) volume 0 T :=
    (continuous_averagedKernel_mul_transpose μ hA hB).intervalIntegrable 0 T
  have hcomp := intervalIntegral.integral_comp_sub_left
    (f := fun τ ↦ (averagedKernel μ A B τ * (averagedKernel μ A B τ)ᵀ) *ᵥ η) T (a := 0) (b := T)
  simp only [sub_zero, sub_self] at hcomp
  have hforced : (∫ s in (0 : ℝ)..T, averagedKernel μ A B (T - s) *ᵥ u s) = W *ᵥ η := by
    rw [show (fun s ↦ averagedKernel μ A B (T - s) *ᵥ u s) =
        fun s ↦ (averagedKernel μ A B (T - s) * (averagedKernel μ A B (T - s))ᵀ) *ᵥ η from
          funext fun s ↦ by dsimp [u]; rw [mulVec_mulVec],
      hcomp]
    exact eval_η.intervalIntegral_comp_comm hint_W
  have hWη : W *ᵥ η = xStar - ∫ ω, NormedSpace.exp (T • A ω) *ᵥ χ₀ ω ∂μ := by
    dsimp [η]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hW.isUnit),
      one_mulVec]
  rw [hforced, hWη, add_sub_cancel]

private lemma eq_zero_on_Icc_of_continuous_of_integral_eq_zero' {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hg_cont : Continuous g) (hg_nonneg : ∀ s, 0 ≤ g s)
    (hint : ∫ s in a..b, g s = 0) : ∀ s ∈ Set.Icc a b, g s = 0 := by
  have hg_Ioo : ∀ s ∈ Set.Ioo a b, g s = 0 := by
    intro s hs; by_contra hne
    obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp
      ((hg_cont.continuousAt.eventually (Ioi_mem_nhds
        (lt_of_le_of_ne (hg_nonneg s) (Ne.symm hne)))).and (Ioo_mem_nhds hs.1 hs.2))
    have hsub : Set.Ioo (s - δ) (s + δ) ⊆ Function.support g ∩ Set.Ioc a b := fun r hr ↦
      have ⟨hgr, hrIoo⟩ := hδ
        (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      ⟨Function.mem_support.mpr hgr.ne', Set.Ioo_subset_Ioc_self hrIoo⟩
    have hpos_int := (intervalIntegral.integral_pos_iff_support_of_nonneg_ae'
      (Filter.Eventually.of_forall hg_nonneg) (hg_cont.intervalIntegrable a b)).mpr
      ⟨hab, (show 0 < volume (Set.Ioo (s - δ) (s + δ)) by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)).trans_le
          (measure_mono hsub)⟩
    linarith
  exact fun s hs ↦ (closure_Ioo hab.ne ▸
    closure_minimal (s := Set.Ioo a b) (fun r hr ↦ hg_Ioo r hr)
      (isClosed_singleton.preimage hg_cont)) hs

private noncomputable def vecMulCLM (y : n → ℝ) : Matrix n m ℝ →L[ℝ] (m → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ y ᵥ* M
      map_add' := fun M₁ M₂ ↦ vecMul_add M₁ M₂ y
      map_smul' := fun c M ↦ vecMul_smul y c M }

private lemma continuousLinearMap_comp_iteratedDeriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {f : ℝ → E} (hf : ContDiff ℝ (⊤ : WithTop ℕ∞) f) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (L ∘ f) t = L (iteratedDeriv k f t) := by
  rw [iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left hf.contDiffAt (by exact le_top)]
  change L (iteratedFDeriv ℝ k f t fun _ ↦ 1) = L (iteratedDeriv k f t)
  rw [iteratedDeriv_eq_iteratedFDeriv]

private lemma vecMul_averagedKernel_eq_zero_of_forall_vecMul_eq_zero (μ : Measure Ω)
    [IsFiniteMeasure μ] {A : Ω → Matrix n n ℝ} {B : Ω → Matrix n m ℝ}
    (hA : IsBoundedMeasurable A) (hB : IsBoundedMeasurable B) {y : n → ℝ}
    (hy : ∀ k : ℕ, y ᵥ* averagedControllabilityBlock μ A B k = 0) (τ : ℝ) :
    y ᵥ* averagedKernel μ A B τ = 0 := by
  let L := vecMulCLM (m := m) y
  have hL : HasSum (fun _ : ℕ ↦ (0 : m → ℝ)) (L (averagedKernel μ A B τ)) := by
    refine ((hasSum_averagedControllabilityBlock_eq_averagedKernel μ hA hB τ).map
      L.toAddMonoidHom L.continuous).congr_fun fun k ↦ Eq.symm ?_
    change L ((τ ^ k / (Nat.factorial k : ℝ)) • averagedControllabilityBlock μ A B k) = 0
    rw [map_smul]
    change (τ ^ k / (Nat.factorial k : ℝ)) • (y ᵥ* averagedControllabilityBlock μ A B k) = 0
    rw [hy k, smul_zero]
  exact (hasSum_zero.unique hL).symm

private lemma posDef_averagedControllabilityGramian_iff_forall_vecMul_eq_zero (μ : Measure Ω)
    [IsFiniteMeasure μ] {A : Ω → Matrix n n ℝ} {B : Ω → Matrix n m ℝ}
    (hA : IsBoundedMeasurable A) (hB : IsBoundedMeasurable B) {T : ℝ} (hT : 0 < T) :
    (averagedControllabilityGramian μ A B T).PosDef ↔
      ∀ y : n → ℝ, (∀ k : ℕ, y ᵥ* averagedControllabilityBlock μ A B k = 0) → y = 0 := by
  constructor
  · intro hW y hy; by_contra hne
    have hzero : ∀ τ : ℝ, (averagedKernel μ A B τ)ᵀ *ᵥ y = 0 := fun τ ↦ by
      rw [mulVec_transpose]
      exact vecMul_averagedKernel_eq_zero_of_forall_vecMul_eq_zero μ hA hB hy τ
    have hquad : y ⬝ᵥ (averagedControllabilityGramian μ A B T *ᵥ y) = 0 := by
      rw [dotProduct_averagedControllabilityGramian_mulVec μ hA hB T y]; simp [hzero]
    have hpos : 0 < y ⬝ᵥ (averagedControllabilityGramian μ A B T *ᵥ y) := by
      simpa [star_trivial] using hW.dotProduct_mulVec_pos hne
    linarith
  · intro hkalman
    refine posDef_iff_dotProduct_mulVec.mpr
      ⟨isSymm_averagedControllabilityGramian μ A B T, fun y hy ↦ ?_⟩
    rw [star_trivial]
    have hge : 0 ≤ y ⬝ᵥ (averagedControllabilityGramian μ A B T *ᵥ y) := by
      simpa [star_trivial] using
        (posSemidef_averagedControllabilityGramian μ hA hB hT.le).dotProduct_mulVec_nonneg y
    refine lt_of_le_of_ne hge fun hzero ↦ ?_
    rw [dotProduct_averagedControllabilityGramian_mulVec μ hA hB T y] at hzero
    have hg_cont : Continuous fun τ ↦
        ((averagedKernel μ A B τ)ᵀ *ᵥ y) ⬝ᵥ ((averagedKernel μ A B τ)ᵀ *ᵥ y) :=
      (continuous_averagedKernel_transpose_mulVec μ hA hB y).dotProduct
        (continuous_averagedKernel_transpose_mulVec μ hA hB y)
    have hg_zero := eq_zero_on_Icc_of_continuous_of_integral_eq_zero' hT hg_cont
      (fun _ ↦ dotProduct_self_nonneg _) hzero.symm
    have hvec_zero : Set.EqOn (vecMulCLM (m := m) y ∘ averagedKernel μ A B) 0 (Set.Icc 0 T) :=
      fun τ hτ ↦ by
        have hMT := dotProduct_self_eq_zero.mp (hg_zero τ hτ)
        rw [mulVec_transpose] at hMT; exact hMT
    have hk_zero : ∀ k : ℕ, y ᵥ* averagedControllabilityBlock μ A B k = 0 := fun k ↦ by
      let L := vecMulCLM (m := m) y
      have hLM_cd : ContDiff ℝ (k : WithTop ℕ∞) (L ∘ averagedKernel μ A B) :=
        L.contDiff.comp ((contDiff_averagedKernel μ hA hB ⊤).of_le le_top)
      have hid : iteratedDeriv k (L ∘ averagedKernel μ A B) 0 = 0 := by
        rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT) hLM_cd.contDiffAt
          (Set.left_mem_Icc.mpr hT.le),
          iteratedDerivWithin_congr hvec_zero (Set.left_mem_Icc.mpr hT.le),
          iteratedDerivWithin_const_zero]
      have hcomp := continuousLinearMap_comp_iteratedDeriv L
        (contDiff_averagedKernel μ hA hB ⊤) k 0
      rw [iteratedDeriv_averagedKernel_zero μ hA hB k, hid] at hcomp
      exact hcomp.symm
    exact hy (hkalman y hk_zero)

/-- **Zuazua's left-annihilator characterization of averaged controllability**: for bounded
measurable $(A, B)$ over a finite measure $\mu$, $(A, B)$ is averaged controllable iff no
nonzero vector $y \in \mathbb{R}^n$ is left-orthogonal to all averaged controllability blocks
$K_k = \int_\Omega A(\omega)^k B(\omega)\,d\mu(\omega)$. -/
theorem isAveragedControllable_iff_forall_vecMul_eq_zero (μ : Measure Ω) [IsFiniteMeasure μ]
    {A : Ω → Matrix n n ℝ} {B : Ω → Matrix n m ℝ}
    (hA : IsBoundedMeasurable A) (hB : IsBoundedMeasurable B) :
    IsAveragedControllable μ A B ↔
      ∀ y : n → ℝ, (∀ k : ℕ, y ᵥ* averagedControllabilityBlock μ A B k = 0) → y = 0 := by
  constructor
  · intro hctrl y hy
    obtain ⟨u, hu_int, hu_eq⟩ := hctrl 0 isBoundedMeasurableVec_zero y 1 zero_lt_one
    have hrepr := averagedEnsembleState_eq_averagedKernel_integral μ hA hB
      isBoundedMeasurableVec_zero zero_le_one (hu_int 1 zero_lt_one)
    rw [hu_eq, show (∫ ω, NormedSpace.exp ((1 : ℝ) • A ω) *ᵥ (0 : Ω → n → ℝ) ω ∂μ) = 0 by simp,
      zero_add] at hrepr
    let dotY : (n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ y ⬝ᵥ v
        map_add' := dotProduct_add y
        map_smul' := fun c v ↦ by simp [dotProduct_smul] }
    have hM_int :
        IntervalIntegrable (fun s ↦ averagedKernel μ A B (1 - s) *ᵥ u s) volume 0 1 := by
      have hdecomp : (fun s ↦ averagedKernel μ A B (1 - s) *ᵥ u s) =
          ∑ j : m, fun s ↦ u s j • (averagedKernel μ A B (1 - s) *ᵥ Pi.single j 1) := by
        ext s i
        have hu_eq' : u s = ∑ j : m, u s j • Pi.single j (1 : ℝ) := by
          ext r; simp [Pi.single_apply]
        have hmul : averagedKernel μ A B (1 - s) *ᵥ u s =
            ∑ j : m, u s j • (averagedKernel μ A B (1 - s) *ᵥ Pi.single j 1) := by
          conv_lhs => rw [hu_eq']
          rw [Matrix.mulVec_sum]
          exact Finset.sum_congr rfl fun j _ ↦ Matrix.mulVec_smul _ _ _
        simp [hmul]
      rw [hdecomp]
      refine IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
      let proj_j : (m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j
      exact IntervalIntegrable.smul_continuousOn
        ⟨proj_j.integrable_comp (hu_int 1 zero_lt_one).1,
          proj_j.integrable_comp (hu_int 1 zero_lt_one).2⟩
        (((continuous_averagedKernel μ hA hB).comp
          (continuous_const.sub continuous_id)).matrix_mulVec continuous_const).continuousOn
    have hdot_yy : y ⬝ᵥ y = 0 := by
      change dotY y = 0
      rw [hrepr, ← dotY.intervalIntegral_comp_comm hM_int]
      have hzero_int : ∀ s : ℝ, dotY (averagedKernel μ A B (1 - s) *ᵥ u s) = 0 := fun s ↦ by
        change y ⬝ᵥ (averagedKernel μ A B (1 - s) *ᵥ u s) = 0
        rw [dotProduct_mulVec,
          vecMul_averagedKernel_eq_zero_of_forall_vecMul_eq_zero μ hA hB hy (1 - s),
          zero_dotProduct]
      simp [hzero_int]
    exact dotProduct_self_eq_zero.mp hdot_yy
  · intro hkalman χ₀ hχ₀ xStar T hT
    obtain ⟨hu_cont, hu_steer⟩ := averagedEnsembleState_gramianSteeringControl μ hA hB hχ₀ hT
      ((posDef_averagedControllabilityGramian_iff_forall_vecMul_eq_zero μ hA hB hT).mpr hkalman)
      xStar
    exact ⟨_, fun T' _ ↦ hu_cont.intervalIntegrable 0 T', hu_steer⟩

/-- **Gramian positive-definiteness criterion for averaged controllability**: for bounded
measurable $(A, B)$, a finite measure $\mu$, and any horizon $T > 0$, $(A, B)$ is averaged
controllable iff `Matrix.averagedControllabilityGramian μ A B T` is positive definite. -/
theorem isAveragedControllable_iff_posDef_averagedControllabilityGramian (μ : Measure Ω)
    [IsFiniteMeasure μ] {A : Ω → Matrix n n ℝ} {B : Ω → Matrix n m ℝ}
    (hA : IsBoundedMeasurable A) (hB : IsBoundedMeasurable B) {T : ℝ} (hT : 0 < T) :
    IsAveragedControllable μ A B ↔ (averagedControllabilityGramian μ A B T).PosDef :=
  (isAveragedControllable_iff_forall_vecMul_eq_zero μ hA hB).trans
    (posDef_averagedControllabilityGramian_iff_forall_vecMul_eq_zero μ hA hB hT).symm

/-- **Gramian invertibility criterion for averaged controllability**: for bounded measurable
$(A, B)$, a finite measure $\mu$, and any horizon $T > 0$, $(A, B)$ is averaged controllable iff
`Matrix.averagedControllabilityGramian μ A B T` is invertible (`IsUnit`). -/
theorem isAveragedControllable_iff_isUnit_averagedControllabilityGramian (μ : Measure Ω)
    [IsFiniteMeasure μ] {A : Ω → Matrix n n ℝ} {B : Ω → Matrix n m ℝ}
    (hA : IsBoundedMeasurable A) (hB : IsBoundedMeasurable B) {T : ℝ} (hT : 0 < T) :
    IsAveragedControllable μ A B ↔ IsUnit (averagedControllabilityGramian μ A B T) := by
  rw [isAveragedControllable_iff_posDef_averagedControllabilityGramian μ hA hB hT]
  refine ⟨fun h ↦ h.isUnit, fun hunit ↦ ?_⟩
  have hpsd := posSemidef_averagedControllabilityGramian μ hA hB hT.le
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hpsd.isHermitian, fun y hy ↦ ?_⟩
  rw [star_trivial]
  have hge : 0 ≤ y ⬝ᵥ (averagedControllabilityGramian μ A B T *ᵥ y) := by
    simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg y
  refine lt_of_le_of_ne hge fun hzero ↦ ?_
  have hmul : averagedControllabilityGramian μ A B T *ᵥ y = 0 :=
    (hpsd.dotProduct_mulVec_zero_iff).mp (by simpa [star_trivial] using hzero.symm)
  have hinv := congrArg (fun v ↦ (averagedControllabilityGramian μ A B T)⁻¹ *ᵥ v) hmul
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
    one_mulVec, mulVec_zero] at hinv
  exact hy hinv

/-- **Zuazua's column-span characterization of averaged controllability**: for bounded measurable
$(A, B)$ over a finite measure $\mu$, $(A, B)$ is averaged controllable iff the columns of all
averaged controllability blocks $\int_\Omega A(\omega)^k B(\omega)\,d\mu(\omega)$
($k \in \mathbb{N}$) span $\mathbb{R}^n$. -/
theorem isAveragedControllable_iff_span_col_eq_top (μ : Measure Ω) [IsFiniteMeasure μ]
    {A : Ω → Matrix n n ℝ} {B : Ω → Matrix n m ℝ}
    (hA : IsBoundedMeasurable A) (hB : IsBoundedMeasurable B) :
    IsAveragedControllable μ A B ↔
      Submodule.span ℝ (Set.range (averagedControllabilityCol μ A B)) = ⊤ := by
  rw [isAveragedControllable_iff_forall_vecMul_eq_zero μ hA hB]
  let S : Submodule ℝ (n → ℝ) := Submodule.span ℝ (Set.range (averagedControllabilityCol μ A B))
  have horth_iff :
      (∀ y : n → ℝ, (∀ k : ℕ, y ᵥ* averagedControllabilityBlock μ A B k = 0) → y = 0) ↔
        ∀ y : n → ℝ, (∀ v ∈ S, y ⬝ᵥ v = 0) → y = 0 := by
    refine ⟨fun h y hy ↦ h y fun k ↦ funext fun j ↦
      hy (averagedControllabilityCol μ A B (k, j)) (Submodule.subset_span ⟨(k, j), rfl⟩),
      fun h y hy ↦ h y fun v hv ↦ ?_⟩
    refine Submodule.span_induction (p := fun w _ ↦ y ⬝ᵥ w = 0) ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [dotProduct_add, h₁, h₂, add_zero])
      (fun c _ _ hw ↦ by rw [dotProduct_smul, hw, smul_zero]) hv
    rintro _ ⟨⟨k, j⟩, rfl⟩
    exact congrFun (hy k) j
  rw [horth_iff]
  constructor
  · intro h; by_contra hne
    let e : (n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm
    let SE : Submodule ℝ (EuclideanSpace ℝ n) := Submodule.map e.toLinearMap S
    have hSE_ne : SE ≠ ⊤ := fun htop ↦ hne <| Submodule.eq_top_iff'.mpr fun v ↦ by
      obtain ⟨w, hw, hwe⟩ := Submodule.mem_map.mp (htop ▸ Submodule.mem_top : e v ∈ SE)
      exact (e.injective hwe) ▸ hw
    have hSE_closed : IsClosed (SE : Set (EuclideanSpace ℝ n)) := SE.isClosed_of_finiteDimensional
    have hbot : SEᗮ ≠ ⊥ := fun hbot ↦ hSE_ne ((Submodule.orthogonal_eq_bot_iff).mp hbot)
    obtain ⟨yE, hyE_mem, hyE_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hy0 : yE.ofLp ≠ 0 := fun h0 ↦ hyE_ne (by ext i; exact congrFun h0 i)
    refine hy0 (h yE.ofLp fun v hv ↦ ?_)
    have hinner := (Submodule.mem_orthogonal' SE yE).mp hyE_mem
      (e v) (Submodule.mem_map_of_mem hv)
    simpa [e, PiLp.inner_apply, dotProduct, mul_comm] using hinner
  · intro htop y hy
    have hS_top : S = ⊤ := htop
    exact dotProduct_self_eq_zero.mp (hy y (hS_top ▸ Submodule.mem_top))

/-- **Zuazua's finite-submatrix Kalman rank criterion**: for bounded measurable $(A, B)$ over a
finite measure $\mu$, $(A, B)$ is averaged controllable iff there exist $N \in \mathbb{N}$
and $N$ column indices $\mathrm{cols} : \mathrm{Fin}\,N \to \mathbb{N} \times m$ such that the
resulting $n \times N$ matrix of averaged controllability columns has rank $|n|$. -/
theorem isAveragedControllable_iff_exists_fin_submatrix_rank (μ : Measure Ω) [IsFiniteMeasure μ]
    {A : Ω → Matrix n n ℝ} {B : Ω → Matrix n m ℝ}
    (hA : IsBoundedMeasurable A) (hB : IsBoundedMeasurable B) :
    IsAveragedControllable μ A B ↔
      ∃ (N : ℕ) (cols : Fin N → ℕ × m),
        (Matrix.of fun r c ↦
          averagedControllabilityCol μ A B (cols c) r).rank = Fintype.card n := by
  rw [isAveragedControllable_iff_span_col_eq_top μ hA hB]
  constructor
  · intro htop
    have hex : ∀ i : n, ∃ c : (ℕ × m) →₀ ℝ,
        c.sum (fun p a ↦ a • averagedControllabilityCol μ A B p) = Pi.single i (1 : ℝ) := fun i ↦
      (Finsupp.mem_span_range_iff_exists_finsupp).mp (htop ▸ Submodule.mem_top)
    choose coeff hcoeff using hex
    let s : Finset (ℕ × m) := Finset.univ.biUnion fun i ↦ (coeff i).support
    let e : Fin s.card ≃ s := s.equivFin.symm
    let cols : Fin s.card → ℕ × m := fun c ↦ (e c).1
    let M : Matrix n (Fin s.card) ℝ :=
      Matrix.of fun r c ↦ averagedControllabilityCol μ A B (cols c) r
    refine ⟨s.card, cols, ?_⟩
    have hrange : LinearMap.range M.mulVecLin = ⊤ := by
      rw [Submodule.eq_top_iff']; intro x
      have hx : x = ∑ i : n, x i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
      rw [hx]
      refine Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ (x i) ⟨fun c ↦ coeff i (cols c), ?_⟩
      change M *ᵥ (fun c ↦ coeff i (cols c)) = Pi.single i (1 : ℝ)
      have hMv : M *ᵥ (fun c ↦ coeff i (cols c)) =
          ∑ c : Fin s.card, coeff i (cols c) • averagedControllabilityCol μ A B (cols c) := by
        ext r; simp [M, Matrix.mulVec, dotProduct, mul_comm]
      have hsum_s :
          (∑ c : Fin s.card, coeff i (cols c) • averagedControllabilityCol μ A B (cols c)) =
          ∑ p ∈ s, coeff i p • averagedControllabilityCol μ A B p := by
        rw [← Finset.sum_coe_sort s]
        exact Fintype.sum_equiv e _
          (fun p ↦ coeff i p.1 • averagedControllabilityCol μ A B p.1) fun _ ↦ rfl
      rw [hMv, hsum_s, ← Finset.sum_subset
        (Finset.subset_biUnion_of_mem (fun i ↦ (coeff i).support) (Finset.mem_univ i))
        fun p _ hp ↦ by simp [Finsupp.notMem_support_iff.mp hp]]
      exact hcoeff i
    rw [Matrix.rank, hrange, finrank_top, Module.finrank_fintype_fun_eq_card]
  · rintro ⟨N, cols, hrank⟩
    let M : Matrix n (Fin N) ℝ := Matrix.of fun r c ↦ averagedControllabilityCol μ A B (cols c) r
    have hrange : LinearMap.range M.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq <| by
      rw [← Matrix.rank, hrank, Module.finrank_fintype_fun_eq_card]
    refine le_antisymm le_top fun x _ ↦ ?_
    obtain ⟨v, rfl⟩ := (hrange ▸ Submodule.mem_top : x ∈ LinearMap.range M.mulVecLin)
    have hMv : M.mulVecLin v = ∑ c : Fin N, v c • averagedControllabilityCol μ A B (cols c) := by
      ext r; simp [M, Matrix.mulVec, dotProduct, mul_comm]
    rw [hMv]
    exact Submodule.sum_mem _ fun c _ ↦
      Submodule.smul_mem _ (v c) (Submodule.subset_span ⟨cols c, rfl⟩)

/-- **Exact-size submatrix Kalman rank criterion**: for bounded measurable $(A, B)$ over a finite
measure $\mu$, $(A, B)$ is averaged controllable iff there exists a choice of $|n|$ column
indices $\mathrm{cols} : \mathrm{Fin}\,|n| \to \mathbb{N} \times m$ whose $|n| \times |n|$
matrix of averaged controllability columns has full rank $|n|$. -/
theorem isAveragedControllable_iff_exists_card_submatrix_rank (μ : Measure Ω) [IsFiniteMeasure μ]
    {A : Ω → Matrix n n ℝ} {B : Ω → Matrix n m ℝ}
    (hA : IsBoundedMeasurable A) (hB : IsBoundedMeasurable B) :
    IsAveragedControllable μ A B ↔
      ∃ cols : Fin (Fintype.card n) → ℕ × m,
        (Matrix.of fun r c ↦
          averagedControllabilityCol μ A B (cols c) r).rank = Fintype.card n := by
  constructor
  · intro hctrl
    obtain ⟨N, cols, hrank⟩ :=
      (isAveragedControllable_iff_exists_fin_submatrix_rank μ hA hB).mp hctrl
    let M : Matrix n (Fin N) ℝ := Matrix.of fun r c ↦ averagedControllabilityCol μ A B (cols c) r
    obtain ⟨r, c, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hrank.ge
    refine ⟨fun k ↦ cols (c k), ?_⟩
    let M' : Matrix n (Fin (Fintype.card n)) ℝ :=
      Matrix.of fun row k ↦ averagedControllabilityCol μ A B (cols (c k)) row
    have hsub : M'.submatrix r (Function.Embedding.refl _) = M.submatrix r c := by ext i j; rfl
    exact le_antisymm M'.rank_le_card_height <|
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
        ⟨r, Function.Embedding.refl _, by rwa [hsub]⟩
  · rintro ⟨cols, hrank⟩
    exact (isAveragedControllable_iff_exists_fin_submatrix_rank μ hA hB).mpr
      ⟨Fintype.card n, cols, hrank⟩

end ZuazuaCharacterization

/-! ### 5. Concrete `Fin 2` separation witnesses -/

section FinTwoWitnesses

/-- Uniform probability measure $\frac{1}{2}(\delta_0 + \delta_1)$ on `Fin 2`. -/
noncomputable def uniformFinTwoMeasure : Measure (Fin 2) :=
  (1 / 2 : ENNReal) • (Measure.dirac 0 + Measure.dirac 1)

/-- Defining expression for `Matrix.uniformFinTwoMeasure`. -/
theorem uniformFinTwoMeasure_def :
    uniformFinTwoMeasure = (1 / 2 : ENNReal) • (Measure.dirac 0 + Measure.dirac 1) := rfl

/-- `Matrix.uniformFinTwoMeasure` is a probability measure on `Fin 2`. -/
theorem isProbabilityMeasure_uniformFinTwoMeasure :
    IsProbabilityMeasure uniformFinTwoMeasure := by
  refine ⟨?_⟩
  simp only [uniformFinTwoMeasure_def, smul_apply, add_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
  rw [one_add_one_eq_two, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- Explicit two-point average evaluation of Bochner integrals with respect to
`Matrix.uniformFinTwoMeasure`. -/
theorem integral_uniformFinTwoMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Fin 2 → E) :
    (∫ ω, f ω ∂uniformFinTwoMeasure) = (1 / 2 : ℝ) • (f 0 + f 1) := by
  rw [uniformFinTwoMeasure_def, integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac, show (1 / 2 : ENNReal).toReal = (1 / 2 : ℝ) by norm_num]

private lemma averagedControllabilityBlock_uniformFinTwo_apply
    (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ)
    (k : ℕ) (i : Fin 2) (j : Fin 1) :
    averagedControllabilityBlock uniformFinTwoMeasure A B k i j =
      (1 / 2 : ℝ) * ((A 0 ^ k * B 0) i j + (A 1 ^ k * B 1) i j) := by
  have : IsProbabilityMeasure uniformFinTwoMeasure := isProbabilityMeasure_uniformFinTwoMeasure
  rw [averagedControllabilityBlock_apply uniformFinTwoMeasure
    (isBoundedMeasurable_of_discrete A) (isBoundedMeasurable_of_discrete B) k i j,
    integral_uniformFinTwoMeasure, smul_eq_mul]

/-- **Genuine averaged controllability with individually uncontrollable fibers**: on `Fin 2`
equipped with `Matrix.uniformFinTwoMeasure`, there exists a pair `(A, B)` that is averaged
controllable even though neither `(A 0, B 0)` nor `(A 1, B 1)` is individually controllable. -/
theorem exists_isAveragedControllable_of_not_isControllable_fin_two :
    ∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ),
      IsBoundedMeasurable A ∧ IsBoundedMeasurable B ∧
        ¬ IsControllable (A 0) (B 0) ∧ ¬ IsControllable (A 1) (B 1) ∧
        IsAveragedControllable uniformFinTwoMeasure A B := by
  have : IsProbabilityMeasure uniformFinTwoMeasure := isProbabilityMeasure_uniformFinTwoMeasure
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun ω ↦ if ω = 0 then 0 else 1
  let B : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun ω ↦
    Matrix.of fun i _ ↦ if ω = 0 then (if i = 0 then 1 else 0) else (if i = 1 then 1 else 0)
  have hA_bm : IsBoundedMeasurable A := isBoundedMeasurable_of_discrete A
  have hB_bm : IsBoundedMeasurable B := isBoundedMeasurable_of_discrete B
  have hnot0 : ¬ IsControllable (A 0) (B 0) := by
    rw [isControllable_iff_posDef_controllabilityGramian_card, Fintype.card_fin]
    intro hpos
    have hdiag : 0 < controllabilityGramian (A 0) (B 0) 2 1 1 := hpos.diag_pos
    simp [A, B, controllabilityGramian_def, Finset.sum_range_succ, Matrix.mul_apply] at hdiag
  have hnot1 : ¬ IsControllable (A 1) (B 1) := by
    have hA1 : A 1 = 1 := by simp [A]
    have hB1 : B 1 = singleInputFinTwo := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B, singleInputFinTwo_apply]
    rw [hA1, hB1]; exact not_isControllable_one_singleInputFinTwo
  have havg : IsAveragedControllable uniformFinTwoMeasure A B := by
    rw [isAveragedControllable_iff_exists_fin_submatrix_rank uniformFinTwoMeasure hA_bm hB_bm]
    let cols : Fin 2 → ℕ × Fin 1 := fun k ↦ (k.1, 0)
    refine ⟨2, cols, ?_⟩
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun r c ↦ averagedControllabilityCol uniformFinTwoMeasure A B (cols c) r
    have hdet : M.det = 1 / 4 := by
      simp [M, cols, Matrix.det_fin_two, averagedControllabilityBlock_uniformFinTwo_apply, A, B,
        Matrix.mul_apply]
      norm_num
    exact le_antisymm M.rank_le_card_height <|
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
        ⟨Function.Embedding.refl _, Function.Embedding.refl _,
          by change M.det ≠ 0; rw [hdet]; norm_num⟩
  exact ⟨A, B, hA_bm, hB_bm, hnot0, hnot1, havg⟩

/-- **Failure of averaged controllability despite individually controllable fibers**: on `Fin 2`
equipped with `Matrix.uniformFinTwoMeasure`, there exists a pair `(A, B)` where both `(A 0, B 0)`
and `(A 1, B 1)` are controllable yet `(A, B)` fails averaged controllability. -/
theorem exists_not_isAveragedControllable_of_isControllable_fin_two :
    ∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ),
      IsBoundedMeasurable A ∧ IsBoundedMeasurable B ∧
        IsControllable (A 0) (B 0) ∧ IsControllable (A 1) (B 1) ∧
        ¬ IsAveragedControllable uniformFinTwoMeasure A B := by
  have : IsProbabilityMeasure uniformFinTwoMeasure := isProbabilityMeasure_uniformFinTwoMeasure
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun ω ↦ Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then (if ω = 0 then 1 else -1) else 0
  let B : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ :=
    fun _ ↦ Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hA_bm : IsBoundedMeasurable A := isBoundedMeasurable_of_discrete A
  have hB_bm : IsBoundedMeasurable B := isBoundedMeasurable_of_discrete B
  have hctrl : ∀ ω : Fin 2, IsControllable (A ω) (B ω) := fun ω ↦ by
    rw [isControllable_iff_posDef_controllabilityGramian_card, Fintype.card_fin]
    have hgram : controllabilityGramian (A ω) (B ω) 2 = 1 := by
      ext i j; fin_cases ω <;> fin_cases i <;> fin_cases j <;>
        simp [A, B, controllabilityGramian_def, Finset.sum_range_succ, Matrix.mul_apply]
    rw [hgram]; exact PosDef.one
  have hnot_avg : ¬ IsAveragedControllable uniformFinTwoMeasure A B := by
    rw [isAveragedControllable_iff_forall_vecMul_eq_zero uniformFinTwoMeasure hA_bm hB_bm]
    push Not
    let y : Fin 2 → ℝ := Pi.single 1 1
    refine ⟨y, fun k ↦ ?_, fun hy0 ↦ by have h1 := congrFun hy0 1; simp [y] at h1⟩
    ext j; fin_cases j
    change (y ᵥ* averagedControllabilityBlock uniformFinTwoMeasure A B k) 0 = 0
    have hvec : (y ᵥ* averagedControllabilityBlock uniformFinTwoMeasure A B k) 0 =
        averagedControllabilityBlock uniformFinTwoMeasure A B k 1 0 := by
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, y]
    rw [hvec, averagedControllabilityBlock_uniformFinTwo_apply]
    rcases k with _ | _ | k
    · simp [A, B]
    · simp [A, B, Matrix.mul_apply]
    · have hsq : ∀ ω : Fin 2, A ω ^ 2 = 0 := fun ω ↦ by
        ext r c; fin_cases r <;> fin_cases c <;> simp [A, sq, Matrix.mul_apply]
      have hpow : ∀ ω : Fin 2, A ω ^ (k + 2) = 0 := fun ω ↦ by
        rw [add_comm, pow_add, hsq ω, Matrix.zero_mul]
      simp [hpow]
  exact ⟨A, B, hA_bm, hB_bm, hctrl 0, hctrl 1, hnot_avg⟩

/-- Combined non-vacuity and separation witness for `Matrix.IsAveragedControllable` on `Fin 2`.
-/
theorem exists_isAveragedControllable_and_not_fin_two :
    (∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ),
      IsBoundedMeasurable A ∧ IsBoundedMeasurable B ∧
        IsAveragedControllable uniformFinTwoMeasure A B) ∧
    (∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ),
      IsBoundedMeasurable A ∧ IsBoundedMeasurable B ∧
        ¬ IsAveragedControllable uniformFinTwoMeasure A B) := by
  obtain ⟨A₁, B₁, hA₁, hB₁, _, _, hpos⟩ :=
    exists_isAveragedControllable_of_not_isControllable_fin_two
  obtain ⟨A₂, B₂, hA₂, hB₂, _, _, hneg⟩ :=
    exists_not_isAveragedControllable_of_isControllable_fin_two
  exact ⟨⟨A₁, B₁, hA₁, hB₁, hpos⟩, ⟨A₂, B₂, hA₂, hB₂, hneg⟩⟩

end FinTwoWitnesses

end Matrix
