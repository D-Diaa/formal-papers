module

public import PaperLib.Analysis.Approximation.BarronRidge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Recurrent Equilibrium Networks and Equilibrium-Layer Well-Posedness

Reusable optimization infrastructure for Recurrent Equilibrium Networks (RENs),
slope-restricted activation functions on $[0, 1]$, neuron-layer incremental integral quadratic
constraints (IQCs), constructive forward substitution and finite-step fixed-point convergence for
acyclic networks, general equilibrium-layer well-posedness via Banach contraction on
`EuclideanSpace ℝ (Fin n_v)`, and global Lipschitz continuity of the equilibrium, state-transition,
and output maps.

## Main declarations

- **Slope-restricted activations on $[0, 1]$**: `PaperLib.Optimization.IsSlopeRestrictedOnZeroOne`,
  `PaperLib.Optimization.isSlopeRestrictedOnZeroOne_def`,
  `PaperLib.Optimization.isSlopeRestrictedOnZeroOne_iff`,
  `PaperLib.Optimization.IsSlopeRestrictedOnZeroOne.apply`,
  `PaperLib.Optimization.isSlopeRestrictedOnZeroOne_iff_monotone_lipschitz`,
  `PaperLib.Optimization.isSlopeRestrictedOnZeroOne_iff_two_mul_sub_id_lipschitz`,
  `PaperLib.Optimization.IsSlopeRestrictedOnZeroOne.monotone`,
  `PaperLib.Optimization.IsSlopeRestrictedOnZeroOne.abs_sub_le`,
  `PaperLib.Optimization.IsSlopeRestrictedOnZeroOne.abs_two_mul_sub_le`,
  `PaperLib.Optimization.IsSlopeRestrictedOnZeroOne.comp_affine`,
  `PaperLib.Optimization.isSlopeRestrictedOnZeroOne_relu`, `PaperLib.Optimization.hardSigmoid`,
  `PaperLib.Optimization.hardSigmoid_def`, `PaperLib.Optimization.hardSigmoid_apply`,
  `PaperLib.Optimization.isSlopeRestrictedOnZeroOne_hardSigmoid`,
  `PaperLib.Optimization.isSlopeRestrictedOnZeroOne_tanh`,
  `PaperLib.Optimization.sigmoid_eq_half_add_half_tanh`,
  `PaperLib.Optimization.isSlopeRestrictedOnZeroOne_sigmoid`.
- **Neuron-layer incremental IQCs**: `PaperLib.Optimization.neuronLayer_incremental_iqc`,
  `PaperLib.Optimization.dotProduct_iqcBlock_mulVec`, `PaperLib.Optimization.neuronLayer_block_iqc`.
- **REN architecture, equilibrium predicates, and readout maps**:
  `PaperLib.Optimization.RecurrentEquilibriumNet`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.IsAcyclic`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.isAcyclic_def`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.isAcyclic_iff`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.IsEquilibrium`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.isEquilibrium_def`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.isEquilibrium_iff`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.IsWellPosed`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.isWellPosed_def`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.isWellPosed_iff`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.equilibrium`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.equilibrium_def`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.isEquilibrium_equilibrium`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.eq_equilibrium_of_isEquilibrium`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.nextState`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.nextState_def`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.nextState_apply`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.output`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.output_def`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.output_apply`.
- **Acyclic forward substitution and fixed-point convergence**:
  `PaperLib.Optimization.RecurrentEquilibriumNet.acyclicPrefix`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.acyclicPrefix_zero`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.acyclicPrefix_succ`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.acyclicEquilibrium`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.acyclicEquilibrium_def`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.isEquilibrium_acyclicEquilibrium`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.eq_acyclicEquilibrium_of_isEquilibrium`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.isWellPosed_of_isAcyclic`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.equilibrium_eq_acyclicEquilibrium`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.fixedPointIter`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.fixedPointIter_zero`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.fixedPointIter_succ`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.fixedPointIter_eq_acyclicEquilibrium_of_le`.
- **General LMI well-posedness and global Lipschitz continuity**:
  `PaperLib.Optimization.RecurrentEquilibriumNet.isWellPosed_of_posDef_diagSub`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.lipschitz_equilibrium_of_posDef_diagSub`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.lipschitz_nextState_of_posDef_diagSub`,
  `PaperLib.Optimization.RecurrentEquilibriumNet.lipschitz_output_of_posDef_diagSub`.
- **Concrete `Fin 2` witnesses**: `PaperLib.Optimization.exists_ren_isWellPosed_finTwo`,
  `PaperLib.Optimization.exists_ren_not_isEquilibrium_unique_finTwo`,
  `PaperLib.Optimization.not_posDef_diagSub_two_smul_one_finTwo`.
-/

public section

open Matrix
open scoped NNReal

namespace PaperLib.Optimization

/-! ### 1. Slope-Restricted Activations on `[0, 1]` -/

section SlopeRestricted

/-- A scalar activation `σ : ℝ → ℝ` is slope-restricted on `[0, 1]` if every secant pair `(a, b)`
satisfies `(σ a - σ b) * ((a - b) - (σ a - σ b)) ≥ 0`. -/
def IsSlopeRestrictedOnZeroOne (σ : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ (σ a - σ b) * ((a - b) - (σ a - σ b))

/-- Definitional unfolding of `IsSlopeRestrictedOnZeroOne`. -/
theorem isSlopeRestrictedOnZeroOne_def (σ : ℝ → ℝ) :
    IsSlopeRestrictedOnZeroOne σ =
      (∀ a b : ℝ, 0 ≤ (σ a - σ b) * ((a - b) - (σ a - σ b))) := by rfl

/-- Characterization of `IsSlopeRestrictedOnZeroOne`. -/
@[grind =]
theorem isSlopeRestrictedOnZeroOne_iff (σ : ℝ → ℝ) :
    IsSlopeRestrictedOnZeroOne σ ↔
      ∀ a b : ℝ, 0 ≤ (σ a - σ b) * ((a - b) - (σ a - σ b)) := by rfl

/-- Secant inequality for a function slope-restricted on `[0, 1]`. -/
theorem IsSlopeRestrictedOnZeroOne.apply {σ : ℝ → ℝ} (hσ : IsSlopeRestrictedOnZeroOne σ)
    (a b : ℝ) : 0 ≤ (σ a - σ b) * ((a - b) - (σ a - σ b)) :=
  hσ a b

/-- A scalar function is slope-restricted on `[0, 1]` if and only if it is monotone and
`1`-Lipschitz. -/
theorem isSlopeRestrictedOnZeroOne_iff_monotone_lipschitz (σ : ℝ → ℝ) :
    IsSlopeRestrictedOnZeroOne σ ↔ Monotone σ ∧ ∀ a b : ℝ, |σ a - σ b| ≤ |a - b| := by
  rw [isSlopeRestrictedOnZeroOne_iff]
  constructor
  · intro hσ
    refine ⟨fun a b hab ↦ ?_, fun a b ↦ ?_⟩
    · by_contra hlt
      push Not at hlt
      have hsec := hσ a b
      have h1 : σ a - σ b > 0 := sub_pos.mpr hlt
      have h2 : (a - b) - (σ a - σ b) < 0 := by linarith
      have hneg : (σ a - σ b) * ((a - b) - (σ a - σ b)) < 0 :=
        mul_neg_of_pos_of_neg h1 h2
      linarith
    · rw [← sq_le_sq]
      have hsec := hσ a b
      nlinarith [sq_nonneg ((a - b) - (σ a - σ b))]
  · rintro ⟨hmono, hlip⟩ a b
    rcases le_total b a with hba | hab
    · have h1 : 0 ≤ σ a - σ b := sub_nonneg.mpr (hmono hba)
      have h2 : σ a - σ b ≤ a - b := by
        have habs := hlip a b
        rwa [abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.mpr hba)] at habs
      exact mul_nonneg h1 (sub_nonneg.mpr h2)
    · have h1 : 0 ≤ σ b - σ a := sub_nonneg.mpr (hmono hab)
      have h2 : σ b - σ a ≤ b - a := by
        have habs := hlip b a
        rwa [abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.mpr hab)] at habs
      have hprod : 0 ≤ (σ b - σ a) * ((b - a) - (σ b - σ a)) :=
        mul_nonneg h1 (sub_nonneg.mpr h2)
      have heq : (σ a - σ b) * ((a - b) - (σ a - σ b)) =
          (σ b - σ a) * ((b - a) - (σ b - σ a)) := by ring
      rw [heq]
      exact hprod

/-- A scalar function `σ` is slope-restricted on `[0, 1]` if and only if its reflected operator
`2 * σ - id` is `1`-Lipschitz. -/
theorem isSlopeRestrictedOnZeroOne_iff_two_mul_sub_id_lipschitz (σ : ℝ → ℝ) :
    IsSlopeRestrictedOnZeroOne σ ↔
      ∀ a b : ℝ, |2 * (σ a - σ b) - (a - b)| ≤ |a - b| := by
  rw [isSlopeRestrictedOnZeroOne_iff]
  refine forall₂_congr fun a b ↦ ?_
  rw [← sq_le_sq]
  have hid : (a - b) ^ 2 - (2 * (σ a - σ b) - (a - b)) ^ 2 =
      4 * ((σ a - σ b) * ((a - b) - (σ a - σ b))) := by ring
  constructor <;> intro h <;> linarith [hid]

/-- Every function slope-restricted on `[0, 1]` is monotone. -/
theorem IsSlopeRestrictedOnZeroOne.monotone {σ : ℝ → ℝ} (hσ : IsSlopeRestrictedOnZeroOne σ) :
    Monotone σ :=
  ((isSlopeRestrictedOnZeroOne_iff_monotone_lipschitz σ).mp hσ).1

/-- Every function slope-restricted on `[0, 1]` is `1`-Lipschitz. -/
theorem IsSlopeRestrictedOnZeroOne.abs_sub_le {σ : ℝ → ℝ} (hσ : IsSlopeRestrictedOnZeroOne σ)
    (a b : ℝ) : |σ a - σ b| ≤ |a - b| :=
  ((isSlopeRestrictedOnZeroOne_iff_monotone_lipschitz σ).mp hσ).2 a b

/-- Reflected nonexpansiveness `|2 * (σ a - σ b) - (a - b)| ≤ |a - b|` for any function
slope-restricted on `[0, 1]`. -/
theorem IsSlopeRestrictedOnZeroOne.abs_two_mul_sub_le {σ : ℝ → ℝ}
    (hσ : IsSlopeRestrictedOnZeroOne σ) (a b : ℝ) :
    |2 * (σ a - σ b) - (a - b)| ≤ |a - b| :=
  ((isSlopeRestrictedOnZeroOne_iff_two_mul_sub_id_lipschitz σ).mp hσ) a b

/-- Positive diagonal pre- and post-scaling `x ↦ c + α * σ (β * x)` preserves slope restriction
on `[0, 1]` whenever `0 ≤ α`, `0 ≤ β`, and `α * β ≤ 1`. -/
theorem IsSlopeRestrictedOnZeroOne.comp_affine {σ : ℝ → ℝ} (hσ : IsSlopeRestrictedOnZeroOne σ)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α * β ≤ 1) (c : ℝ) :
    IsSlopeRestrictedOnZeroOne (fun x ↦ c + α * σ (β * x)) := by
  rw [isSlopeRestrictedOnZeroOne_iff_monotone_lipschitz]
  refine ⟨fun a b hab ↦ ?_, fun a b ↦ ?_⟩
  · exact add_le_add_right
      (mul_le_mul_of_nonneg_left (hσ.monotone (mul_le_mul_of_nonneg_left hab hβ)) hα) c
  · have hsub : (c + α * σ (β * a)) - (c + α * σ (β * b)) = α * (σ (β * a) - σ (β * b)) := by
      ring
    rw [hsub, abs_mul, abs_of_nonneg hα]
    calc α * |σ (β * a) - σ (β * b)|
        ≤ α * |β * a - β * b| := mul_le_mul_of_nonneg_left (hσ.abs_sub_le _ _) hα
      _ = (α * β) * |a - b| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hβ, mul_assoc]
      _ ≤ 1 * |a - b| := mul_le_mul_of_nonneg_right hαβ (abs_nonneg _)
      _ = |a - b| := one_mul _

/-- The scalar ReLU activation `Real.relu` is slope-restricted on `[0, 1]`. -/
theorem isSlopeRestrictedOnZeroOne_relu : IsSlopeRestrictedOnZeroOne Real.relu :=
  (isSlopeRestrictedOnZeroOne_iff_monotone_lipschitz Real.relu).mpr
    ⟨Real.relu_mono, Real.abs_relu_sub_relu_le⟩

/-- Scalar hard-sigmoid activation `hardSigmoid x = min 1 (max 0 x)`. -/
def hardSigmoid (x : ℝ) : ℝ := min 1 (max 0 x)

/-- Definitional equation for `PaperLib.Optimization.hardSigmoid`. -/
theorem hardSigmoid_def (x : ℝ) : hardSigmoid x = min 1 (max 0 x) := by rfl

/-- Evaluation equation for `PaperLib.Optimization.hardSigmoid`. -/
@[simp, grind =]
theorem hardSigmoid_apply (x : ℝ) : hardSigmoid x = min 1 (max 0 x) := by rfl

/-- The scalar hard-sigmoid activation is slope-restricted on `[0, 1]`. -/
theorem isSlopeRestrictedOnZeroOne_hardSigmoid : IsSlopeRestrictedOnZeroOne hardSigmoid := by
  rw [isSlopeRestrictedOnZeroOne_iff_monotone_lipschitz]
  refine ⟨fun a b hab ↦ min_le_min le_rfl (max_le_max le_rfl hab), fun a b ↦ ?_⟩
  simp only [hardSigmoid_apply]
  have hmin : ∀ u v : ℝ, |min 1 u - min 1 v| ≤ |u - v| := by
    intro u v
    rw [← sq_le_sq]
    rcases le_total 1 u with hu | hu <;> rcases le_total 1 v with hv | hv <;>
      simp [hu, hv] <;> nlinarith
  have hmax : ∀ u v : ℝ, |max 0 u - max 0 v| ≤ |u - v| := by
    intro u v
    rw [← sq_le_sq]
    rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv <;>
      simp [hu, hv] <;> nlinarith
  exact (hmin _ _).trans (hmax a b)

private lemma isSlopeRestrictedOnZeroOne_of_hasDerivAt {f f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hbounds : ∀ x : ℝ, 0 ≤ f' x ∧ f' x ≤ 1) :
    IsSlopeRestrictedOnZeroOne f := by
  rw [isSlopeRestrictedOnZeroOne_iff]
  suffices hlt : ∀ a b : ℝ, b < a → 0 ≤ (f a - f b) * ((a - b) - (f a - f b)) by
    intro a b
    rcases lt_trichotomy a b with hab | rfl | hba
    · have heq : (f a - f b) * ((a - b) - (f a - f b)) =
          (f b - f a) * ((b - a) - (f b - f a)) := by ring
      rw [heq]
      exact hlt b a hab
    · simp
    · exact hlt a b hba
  intro a b hba
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f f' hba
    (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ hf x)
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hba.ne'
  have hfa : f a - f b = f' c * (a - b) := (div_eq_iff hsub).mp hc.symm
  have heq : (f a - f b) * ((a - b) - (f a - f b)) = f' c * (1 - f' c) * (a - b) ^ 2 := by
    rw [hfa]
    ring
  rw [heq]
  exact mul_nonneg (mul_nonneg (hbounds c).1 (sub_nonneg.mpr (hbounds c).2)) (sq_nonneg _)

/-- The hyperbolic tangent `Real.tanh` is slope-restricted on `[0, 1]`. -/
theorem isSlopeRestrictedOnZeroOne_tanh : IsSlopeRestrictedOnZeroOne Real.tanh := by
  refine isSlopeRestrictedOnZeroOne_of_hasDerivAt (f' := fun x ↦ (Real.cosh x ^ 2)⁻¹) ?_ ?_
  · intro x
    have hdiv : HasDerivAt (fun t ↦ Real.sinh t / Real.cosh t)
        ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
      (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
    have hfn : (fun t ↦ Real.sinh t / Real.cosh t) = Real.tanh :=
      funext fun t ↦ (Real.tanh_eq_sinh_div_cosh t).symm
    have hval : (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 =
        (Real.cosh x ^ 2)⁻¹ := by
      have hsq : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
        simpa [sq] using Real.cosh_sq_sub_sinh_sq x
      rw [hsq, one_div]
    rwa [hfn, hval] at hdiv
  · intro x
    exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh x))⟩

/-- Identity expressing `Real.sigmoid x` as a shifted and rescaled `Real.tanh`. -/
theorem sigmoid_eq_half_add_half_tanh (x : ℝ) :
    Real.sigmoid x = 1 / 2 + (1 / 2) * Real.tanh (x / 2) := by
  rw [Real.sigmoid_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp (-(x / 2)) = Real.exp (x / 2) * Real.exp (-x) := by
    rw [← Real.exp_add]
    ring_nf
  have : 0 < Real.exp (x / 2) := Real.exp_pos _
  have : 0 < Real.exp (-x) := Real.exp_pos _
  have hden : Real.exp (x / 2) + Real.exp (-(x / 2)) ≠ 0 := by positivity
  rw [h1]
  field_simp [hden]
  nlinarith [Real.exp_add (x / 2) (-x), Real.exp_zero]

/-- The scalar logistic sigmoid `Real.sigmoid` is slope-restricted on `[0, 1]`. -/
theorem isSlopeRestrictedOnZeroOne_sigmoid :
    IsSlopeRestrictedOnZeroOne Real.sigmoid := by
  have hfn : Real.sigmoid = fun x ↦ 1 / 2 + (1 / 2) * Real.tanh ((1 / 2) * x) := by
    ext x
    rw [sigmoid_eq_half_add_half_tanh]
    ring_nf
  rw [hfn]
  exact isSlopeRestrictedOnZeroOne_tanh.comp_affine (by norm_num) (by norm_num) (by norm_num) _

end SlopeRestricted

/-! ### 2. Neuron-Layer Incremental Integral Quadratic Constraints -/

section NeuronIQC

/-- Componentwise incremental IQC for a vector activation layer `σ` slope-restricted on `[0, 1]`
with nonnegative diagonal multipliers `Λ`. -/
theorem neuronLayer_incremental_iqc {n_v : ℕ} {σ : ℝ → ℝ}
    (hσ : IsSlopeRestrictedOnZeroOne σ) {Λ : Fin n_v → ℝ} (hΛ : ∀ i, 0 ≤ Λ i)
    (v₁ v₂ : Fin n_v → ℝ) :
    0 ≤ ∑ i : Fin n_v,
      Λ i * ((σ (v₁ i) - σ (v₂ i)) * ((v₁ i - v₂ i) - (σ (v₁ i) - σ (v₂ i)))) :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hΛ i) (hσ.apply (v₁ i) (v₂ i))

/-- Algebraic quadratic-form expansion for the `(0, diag Λ; diag Λ, -2 diag Λ)` IQC block
matrix. -/
theorem dotProduct_iqcBlock_mulVec {n_v : ℕ} (Λ dv dw : Fin n_v → ℝ) :
    (Sum.elim dv dw) ⬝ᵥ
      ((Matrix.fromBlocks 0 (Matrix.diagonal Λ) (Matrix.diagonal Λ)
        ((-2 : ℝ) • Matrix.diagonal Λ)) *ᵥ Sum.elim dv dw) =
      ∑ i : Fin n_v, 2 * Λ i * (dw i * (dv i - dw i)) := by
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
    zero_add, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_diagonal,
    smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Block-matrix incremental IQC for a neuron layer `σ` slope-restricted on `[0, 1]` with
nonnegative diagonal multipliers `Λ`. -/
theorem neuronLayer_block_iqc {n_v : ℕ} {σ : ℝ → ℝ}
    (hσ : IsSlopeRestrictedOnZeroOne σ) {Λ : Fin n_v → ℝ} (hΛ : ∀ i, 0 ≤ Λ i)
    (v₁ v₂ : Fin n_v → ℝ) :
    0 ≤ (Sum.elim (v₁ - v₂) (σ ∘ v₁ - σ ∘ v₂)) ⬝ᵥ
      ((Matrix.fromBlocks 0 (Matrix.diagonal Λ) (Matrix.diagonal Λ)
        ((-2 : ℝ) • Matrix.diagonal Λ)) *ᵥ Sum.elim (v₁ - v₂) (σ ∘ v₁ - σ ∘ v₂)) := by
  rw [dotProduct_iqcBlock_mulVec]
  have hsum : (∑ i : Fin n_v, 2 * Λ i * ((σ ∘ v₁ - σ ∘ v₂) i * ((v₁ - v₂) i -
      (σ ∘ v₁ - σ ∘ v₂) i))) =
      2 * ∑ i : Fin n_v, Λ i * ((σ (v₁ i) - σ (v₂ i)) *
        ((v₁ i - v₂ i) - (σ (v₁ i) - σ (v₂ i)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.sub_apply, Function.comp_apply]
    ring
  rw [hsum]
  exact mul_nonneg zero_le_two (neuronLayer_incremental_iqc hσ hΛ v₁ v₂)

end NeuronIQC

/-! ### 3. Recurrent Equilibrium Network Architecture and Equilibrium Predicates -/

/-- A discrete-time Recurrent Equilibrium Network (REN) with state dimension `n_x`, implicit neuron
layer dimension `n_v`, input dimension `n_u`, output dimension `n_y`, and scalar activation `act`
slope-restricted on `[0, 1]`. -/
@[ext]
structure RecurrentEquilibriumNet (n_x n_v n_u n_y : ℕ) where
  /-- State-to-state transition matrix `A`. -/
  A : Matrix (Fin n_x) (Fin n_x) ℝ
  /-- Equilibrium-neuron-to-state matrix `B₁`. -/
  B₁ : Matrix (Fin n_x) (Fin n_v) ℝ
  /-- External-input-to-state matrix `B₂`. -/
  B₂ : Matrix (Fin n_x) (Fin n_u) ℝ
  /-- State-to-neuron pre-activation matrix `C₁`. -/
  C₁ : Matrix (Fin n_v) (Fin n_x) ℝ
  /-- Internal neuron-to-neuron feedback matrix `D₁₁`. -/
  D₁₁ : Matrix (Fin n_v) (Fin n_v) ℝ
  /-- External-input-to-neuron pre-activation matrix `D₁₂`. -/
  D₁₂ : Matrix (Fin n_v) (Fin n_u) ℝ
  /-- State-to-output readout matrix `C₂`. -/
  C₂ : Matrix (Fin n_y) (Fin n_x) ℝ
  /-- Equilibrium-neuron-to-output readout matrix `D₂₁`. -/
  D₂₁ : Matrix (Fin n_y) (Fin n_v) ℝ
  /-- Direct feedthrough input-to-output matrix `D₂₂`. -/
  D₂₂ : Matrix (Fin n_y) (Fin n_u) ℝ
  /-- State bias vector `b_x`. -/
  bx : Fin n_x → ℝ
  /-- Equilibrium-layer bias vector `b_v`. -/
  bv : Fin n_v → ℝ
  /-- Output bias vector `b_y`. -/
  by_ : Fin n_y → ℝ
  /-- Scalar neuron activation function `σ : ℝ → ℝ`. -/
  act : ℝ → ℝ
  /-- Proof that `act` is slope-restricted on `[0, 1]`. -/
  hact : IsSlopeRestrictedOnZeroOne act

namespace RecurrentEquilibriumNet

section Predicates

variable {n_x n_v n_u n_y : ℕ} (net : RecurrentEquilibriumNet n_x n_v n_u n_y)

/-- A REN is acyclic if its internal neuron feedback matrix `D₁₁` is strictly lower triangular
(`D₁₁ i j = 0` whenever `i ≤ j`). -/
def IsAcyclic : Prop :=
  ∀ i j : Fin n_v, i ≤ j → net.D₁₁ i j = 0

/-- Definitional unfolding of `RecurrentEquilibriumNet.IsAcyclic`. -/
theorem isAcyclic_def :
    net.IsAcyclic = (∀ i j : Fin n_v, i ≤ j → net.D₁₁ i j = 0) := by rfl

/-- Characterization of `RecurrentEquilibriumNet.IsAcyclic`. -/
@[grind =]
theorem isAcyclic_iff :
    net.IsAcyclic ↔ ∀ i j : Fin n_v, i ≤ j → net.D₁₁ i j = 0 := by rfl

/-- A neuron output vector `w : Fin n_v → ℝ` is an equilibrium of `net` at state `x` and input
`u` if `w = act (D₁₁ *ᵥ w + C₁ *ᵥ x + D₁₂ *ᵥ u + bv)` coordinatewise. -/
def IsEquilibrium (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) (w : Fin n_v → ℝ) : Prop :=
  ∀ i : Fin n_v, w i = net.act ((net.D₁₁ *ᵥ w + net.C₁ *ᵥ x + net.D₁₂ *ᵥ u + net.bv) i)

/-- Definitional unfolding of `RecurrentEquilibriumNet.IsEquilibrium`. -/
theorem isEquilibrium_def (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) (w : Fin n_v → ℝ) :
    net.IsEquilibrium x u w =
      (∀ i : Fin n_v, w i = net.act ((net.D₁₁ *ᵥ w + net.C₁ *ᵥ x + net.D₁₂ *ᵥ u + net.bv) i)) :=
  by rfl

/-- Characterization of `RecurrentEquilibriumNet.IsEquilibrium`. -/
@[grind =]
theorem isEquilibrium_iff (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) (w : Fin n_v → ℝ) :
    net.IsEquilibrium x u w ↔
      ∀ i : Fin n_v, w i = net.act ((net.D₁₁ *ᵥ w + net.C₁ *ᵥ x + net.D₁₂ *ᵥ u + net.bv) i) :=
  by rfl

/-- A REN is well-posed if for every state `x` and input `u`, the implicit neuron layer admits a
unique equilibrium `w`. -/
@[expose] def IsWellPosed : Prop :=
  ∀ (x : Fin n_x → ℝ) (u : Fin n_u → ℝ), ∃! w : Fin n_v → ℝ, net.IsEquilibrium x u w

/-- Definitional unfolding of `RecurrentEquilibriumNet.IsWellPosed`. -/
theorem isWellPosed_def :
    net.IsWellPosed =
      (∀ (x : Fin n_x → ℝ) (u : Fin n_u → ℝ), ∃! w : Fin n_v → ℝ, net.IsEquilibrium x u w) :=
  by rfl

/-- Characterization of `RecurrentEquilibriumNet.IsWellPosed`. -/
@[grind =]
theorem isWellPosed_iff :
    net.IsWellPosed ↔
      ∀ (x : Fin n_x → ℝ) (u : Fin n_u → ℝ), ∃! w : Fin n_v → ℝ, net.IsEquilibrium x u w :=
  by rfl

/-- The unique equilibrium neuron vector `w*(x, u)` of a well-posed REN. -/
noncomputable def equilibrium (hwp : net.IsWellPosed) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    Fin n_v → ℝ :=
  (hwp x u).choose

/-- Definitional unfolding of `RecurrentEquilibriumNet.equilibrium`. -/
theorem equilibrium_def (hwp : net.IsWellPosed) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    net.equilibrium hwp x u = (hwp x u).choose := by rfl

/-- The vector `net.equilibrium hwp x u` satisfies the equilibrium fixed-point equation. -/
theorem isEquilibrium_equilibrium (hwp : net.IsWellPosed) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    net.IsEquilibrium x u (net.equilibrium hwp x u) :=
  (hwp x u).choose_spec.1

/-- Uniqueness characterization of `net.equilibrium hwp x u`. -/
theorem eq_equilibrium_of_isEquilibrium (hwp : net.IsWellPosed)
    {x : Fin n_x → ℝ} {u : Fin n_u → ℝ} {w : Fin n_v → ℝ} (hw : net.IsEquilibrium x u w) :
    w = net.equilibrium hwp x u :=
  (hwp x u).choose_spec.2 w hw

/-- Single-step state update `x_{t+1} = A x + B₁ w*(x, u) + B₂ u + b_x` of a well-posed REN. -/
noncomputable def nextState (hwp : net.IsWellPosed) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    Fin n_x → ℝ :=
  net.A *ᵥ x + net.B₁ *ᵥ net.equilibrium hwp x u + net.B₂ *ᵥ u + net.bx

/-- Definitional unfolding of `RecurrentEquilibriumNet.nextState`. -/
theorem nextState_def (hwp : net.IsWellPosed) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    net.nextState hwp x u =
      net.A *ᵥ x + net.B₁ *ᵥ net.equilibrium hwp x u + net.B₂ *ᵥ u + net.bx := by rfl

/-- Evaluation equation for `RecurrentEquilibriumNet.nextState`. -/
@[simp, grind =]
theorem nextState_apply (hwp : net.IsWellPosed) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    net.nextState hwp x u =
      net.A *ᵥ x + net.B₁ *ᵥ net.equilibrium hwp x u + net.B₂ *ᵥ u + net.bx := by rfl

/-- Single-step output map `y_t = C₂ x + D₂₁ w*(x, u) + D₂₂ u + b_y` of a well-posed REN. -/
noncomputable def output (hwp : net.IsWellPosed) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    Fin n_y → ℝ :=
  net.C₂ *ᵥ x + net.D₂₁ *ᵥ net.equilibrium hwp x u + net.D₂₂ *ᵥ u + net.by_

/-- Definitional unfolding of `RecurrentEquilibriumNet.output`. -/
theorem output_def (hwp : net.IsWellPosed) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    net.output hwp x u =
      net.C₂ *ᵥ x + net.D₂₁ *ᵥ net.equilibrium hwp x u + net.D₂₂ *ᵥ u + net.by_ := by rfl

/-- Evaluation equation for `RecurrentEquilibriumNet.output`. -/
@[simp, grind =]
theorem output_apply (hwp : net.IsWellPosed) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    net.output hwp x u =
      net.C₂ *ᵥ x + net.D₂₁ *ᵥ net.equilibrium hwp x u + net.D₂₂ *ᵥ u + net.by_ := by rfl

end Predicates

/-! ### 4. Constructive Forward-Substitution Solver for Acyclic RENs -/

section AcyclicSolver

variable {n_x n_v n_u n_y : ℕ}

/-- Prefix forward-substitution iterates indexed by `k : ℕ`, updating neuron coordinate `k` at
step `k + 1` when `k < n_v`. -/
def acyclicPrefix (net : RecurrentEquilibriumNet n_x n_v n_u n_y)
    (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) : ℕ → Fin n_v → ℝ
  | 0 => 0
  | k + 1 =>
    let w := acyclicPrefix net x u k
    if hk : k < n_v then
      Function.update w ⟨k, hk⟩
        (net.act ((net.D₁₁ *ᵥ w + net.C₁ *ᵥ x + net.D₁₂ *ᵥ u + net.bv) ⟨k, hk⟩))
    else w

/-- Step zero of `acyclicPrefix` initializes the neuron vector to zero. -/
@[simp, grind =]
theorem acyclicPrefix_zero (net : RecurrentEquilibriumNet n_x n_v n_u n_y)
    (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    net.acyclicPrefix x u 0 = 0 := by rfl

/-- Step `k + 1` of `acyclicPrefix` updates coordinate `k` when `k < n_v`. -/
@[simp, grind =]
theorem acyclicPrefix_succ (net : RecurrentEquilibriumNet n_x n_v n_u n_y)
    (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) (k : ℕ) :
    net.acyclicPrefix x u (k + 1) =
      if hk : k < n_v then
        Function.update (net.acyclicPrefix x u k) ⟨k, hk⟩
          (net.act ((net.D₁₁ *ᵥ net.acyclicPrefix x u k +
            net.C₁ *ᵥ x + net.D₁₂ *ᵥ u + net.bv) ⟨k, hk⟩))
      else net.acyclicPrefix x u k := by rfl

/-- Constructive equilibrium solver for acyclic RENs by `n_v` forward-substitution steps. -/
def acyclicEquilibrium (net : RecurrentEquilibriumNet n_x n_v n_u n_y)
    (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) : Fin n_v → ℝ :=
  net.acyclicPrefix x u n_v

/-- Definitional equation for `RecurrentEquilibriumNet.acyclicEquilibrium`. -/
theorem acyclicEquilibrium_def (net : RecurrentEquilibriumNet n_x n_v n_u n_y)
    (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    net.acyclicEquilibrium x u = net.acyclicPrefix x u n_v := by rfl

private lemma mulVec_eq_of_isAcyclic {net : RecurrentEquilibriumNet n_x n_v n_u n_y}
    (hacyc : net.IsAcyclic) (i : Fin n_v) {w₁ w₂ : Fin n_v → ℝ}
    (hw : ∀ j : Fin n_v, j.val < i.val → w₁ j = w₂ j) :
    (net.D₁₁ *ᵥ w₁) i = (net.D₁₁ *ᵥ w₂) i := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_or_ge j.val i.val with hlt | hge
  · rw [hw j hlt]
  · rw [hacyc i j hge, zero_mul, zero_mul]

private lemma acyclicPrefix_succ_of_lt (net : RecurrentEquilibriumNet n_x n_v n_u n_y)
    (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) {k : ℕ} {i : Fin n_v} (hik : i.val < k) :
    net.acyclicPrefix x u (k + 1) i = net.acyclicPrefix x u k i := by
  dsimp only [acyclicPrefix]
  split_ifs with hk
  · exact Function.update_of_ne (Fin.ne_of_val_ne hik.ne) _ _
  · rfl

private lemma acyclicPrefix_spec {net : RecurrentEquilibriumNet n_x n_v n_u n_y}
    (hacyc : net.IsAcyclic) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    ∀ (k : ℕ) (i : Fin n_v), i.val < k →
      net.acyclicPrefix x u k i =
        net.act ((net.D₁₁ *ᵥ net.acyclicPrefix x u k +
          net.C₁ *ᵥ x + net.D₁₂ *ᵥ u + net.bv) i)
  | 0, i, hi => by omega
  | k + 1, i, hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | hik
    · rw [net.acyclicPrefix_succ_of_lt x u hik, acyclicPrefix_spec hacyc x u k i hik]
      congr 1
      simp only [Pi.add_apply]
      rw [mulVec_eq_of_isAcyclic hacyc i fun j hj ↦
        (net.acyclicPrefix_succ_of_lt x u (hj.trans hik)).symm]
    · have hk : k < n_v := hik ▸ i.isLt
      have hidx : (⟨k, hk⟩ : Fin n_v) = i := Fin.ext hik.symm
      have hval : net.acyclicPrefix x u (k + 1) i =
          net.act ((net.D₁₁ *ᵥ net.acyclicPrefix x u k +
            net.C₁ *ᵥ x + net.D₁₂ *ᵥ u + net.bv) i) := by
        dsimp only [acyclicPrefix]
        rw [dite_eq_left hk, hidx, Function.update_self]
      rw [hval]
      congr 1
      simp only [Pi.add_apply]
      rw [mulVec_eq_of_isAcyclic hacyc i fun j hj ↦
        (net.acyclicPrefix_succ_of_lt x u (hik ▸ hj)).symm]

/-- The vector produced by `acyclicEquilibrium` is an equilibrium whenever `net.IsAcyclic`. -/
theorem isEquilibrium_acyclicEquilibrium {net : RecurrentEquilibriumNet n_x n_v n_u n_y}
    (hacyc : net.IsAcyclic) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    net.IsEquilibrium x u (net.acyclicEquilibrium x u) :=
  fun i ↦ acyclicPrefix_spec hacyc x u n_v i i.isLt

/-- Synchronous fixed-point iteration `w_{k+1} = act (D₁₁ w_k + C₁ x + D₁₂ u + bv)` starting from
`w₀`. -/
def fixedPointIter (net : RecurrentEquilibriumNet n_x n_v n_u n_y)
    (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) (w₀ : Fin n_v → ℝ) :
    ℕ → Fin n_v → ℝ
  | 0 => w₀
  | k + 1 => fun i ↦
    net.act ((net.D₁₁ *ᵥ fixedPointIter net x u w₀ k + net.C₁ *ᵥ x + net.D₁₂ *ᵥ u + net.bv) i)

/-- Step zero of `fixedPointIter` returns the initial iterate `w₀`. -/
@[simp, grind =]
theorem fixedPointIter_zero (net : RecurrentEquilibriumNet n_x n_v n_u n_y)
    (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) (w₀ : Fin n_v → ℝ) :
    net.fixedPointIter x u w₀ 0 = w₀ := by rfl

/-- Step `k + 1` of `fixedPointIter` applies one synchronous layer update. -/
@[simp, grind =]
theorem fixedPointIter_succ (net : RecurrentEquilibriumNet n_x n_v n_u n_y)
    (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) (w₀ : Fin n_v → ℝ) (k : ℕ) :
    net.fixedPointIter x u w₀ (k + 1) = fun i ↦
      net.act ((net.D₁₁ *ᵥ net.fixedPointIter x u w₀ k +
        net.C₁ *ᵥ x + net.D₁₂ *ᵥ u + net.bv) i) := by rfl

private lemma fixedPointIter_eq_of_isEquilibrium_of_lt
    {net : RecurrentEquilibriumNet n_x n_v n_u n_y} (hacyc : net.IsAcyclic)
    {x : Fin n_x → ℝ} {u : Fin n_u → ℝ} {w : Fin n_v → ℝ} (hw : net.IsEquilibrium x u w)
    (w₀ : Fin n_v → ℝ) :
    ∀ (k : ℕ) (i : Fin n_v), i.val < k → net.fixedPointIter x u w₀ k i = w i
  | 0, _, hi => by omega
  | k + 1, i, hi => by
    rw [fixedPointIter_succ, hw i]
    refine congrArg net.act ?_
    simp only [Pi.add_apply]
    rw [mulVec_eq_of_isAcyclic hacyc i fun j hj ↦
      fixedPointIter_eq_of_isEquilibrium_of_lt hacyc hw w₀ k j (by omega)]

/-- Every equilibrium of an acyclic REN coincides with `acyclicEquilibrium`. -/
theorem eq_acyclicEquilibrium_of_isEquilibrium
    {net : RecurrentEquilibriumNet n_x n_v n_u n_y} (hacyc : net.IsAcyclic)
    {x : Fin n_x → ℝ} {u : Fin n_u → ℝ} {w : Fin n_v → ℝ} (hw : net.IsEquilibrium x u w) :
    w = net.acyclicEquilibrium x u := by
  ext i
  have h1 : net.fixedPointIter x u w n_v i = w i :=
    fixedPointIter_eq_of_isEquilibrium_of_lt hacyc hw w n_v i i.isLt
  have h2 : net.fixedPointIter x u w n_v i = net.acyclicEquilibrium x u i :=
    fixedPointIter_eq_of_isEquilibrium_of_lt hacyc
      (isEquilibrium_acyclicEquilibrium hacyc x u) w n_v i i.isLt
  exact h1.symm.trans h2

/-- Every acyclic REN is well-posed. -/
theorem isWellPosed_of_isAcyclic {net : RecurrentEquilibriumNet n_x n_v n_u n_y}
    (hacyc : net.IsAcyclic) : net.IsWellPosed :=
  fun x u ↦ ⟨net.acyclicEquilibrium x u, isEquilibrium_acyclicEquilibrium hacyc x u,
    fun _ hw ↦ eq_acyclicEquilibrium_of_isEquilibrium hacyc hw⟩

/-- For an acyclic REN, the well-posed equilibrium `net.equilibrium hwp x u` coincides with
the constructive forward-substitution solution `net.acyclicEquilibrium x u`. -/
theorem equilibrium_eq_acyclicEquilibrium {net : RecurrentEquilibriumNet n_x n_v n_u n_y}
    (hacyc : net.IsAcyclic) (hwp : net.IsWellPosed) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    net.equilibrium hwp x u = net.acyclicEquilibrium x u :=
  eq_acyclicEquilibrium_of_isEquilibrium hacyc (net.isEquilibrium_equilibrium hwp x u)

/-- For an acyclic REN, synchronous fixed-point iteration from any initial vector `w₀` converges
to `acyclicEquilibrium` in at most `n_v` steps. -/
theorem fixedPointIter_eq_acyclicEquilibrium_of_le
    {net : RecurrentEquilibriumNet n_x n_v n_u n_y} (hacyc : net.IsAcyclic)
    (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) (w₀ : Fin n_v → ℝ) {k : ℕ} (hk : n_v ≤ k) :
    net.fixedPointIter x u w₀ k = net.acyclicEquilibrium x u := by
  ext i
  exact fixedPointIter_eq_of_isEquilibrium_of_lt hacyc
    (isEquilibrium_acyclicEquilibrium hacyc x u) w₀ k i (lt_of_lt_of_le i.isLt hk)

end AcyclicSolver

/-! ### 5. General LMI Well-Posedness via Banach Contraction and Global Lipschitz Bounds -/

section WellPosednessLMI

private lemma exists_pos_mul_dotProduct_le_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ x : Fin n → ℝ, μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hx : x = 0 := funext fun i ↦ Fin.elim0 i
    simp [hx]
  · let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty hM.1.eigenvalues
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hM.1.eigenvalues
    have hμ_pos : 0 < μ := by
      change 0 < Finset.univ.inf' Finset.univ_nonempty hM.1.eigenvalues
      rw [hi₀]
      exact hM.eigenvalues_pos i₀
    refine ⟨μ, hμ_pos, fun x ↦ ?_⟩
    let U := hM.1.eigenvectorUnitary
    let Ddiff : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ hM.1.eigenvalues i - μ)
    have hDdiff_psd : Ddiff.PosSemidef :=
      Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i))
    have hspec : M - μ • (1 : Matrix (Fin n) (Fin n) ℝ) =
        Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U Ddiff := by
      have hm : M = Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U
          (Matrix.diagonal hM.1.eigenvalues) := hM.1.spectral_theorem
      have hd : Matrix.diagonal hM.1.eigenvalues - μ • (1 : Matrix (Fin n) (Fin n) ℝ) = Ddiff := by
        ext i j
        by_cases hij : i = j <;> simp [Ddiff, hij]
      calc M - μ • (1 : Matrix (Fin n) (Fin n) ℝ)
          = Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U
              (Matrix.diagonal hM.1.eigenvalues) - μ • 1 := by rw [← hm]
        _ = Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U
              (Matrix.diagonal hM.1.eigenvalues - μ • 1) := by rw [map_sub, map_smul, map_one]
        _ = Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U Ddiff := by rw [hd]
    have hpsd : (M - μ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
      rw [hspec, Unitary.conjStarAlgAut_apply]
      exact hDdiff_psd.mul_mul_conjTranspose_same (U : Matrix (Fin n) (Fin n) ℝ)
    have hnonneg := hpsd.dotProduct_mulVec_nonneg x
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      sub_nonneg] at hnonneg
    simpa [dotProduct_smul, smul_eq_mul] using hnonneg

private lemma dotProduct_mulVec_self_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ (∑ i : Fin m, ∑ j : Fin n, A i j ^ 2) * (x ⬝ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp_rw [← sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) x

private lemma isUnit_two_smul_one_sub {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hM : ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - D - Dᵀ).PosDef) :
    IsUnit ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - D) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  let v : Fin n → ℝ := x - y
  have hx : ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - D) *ᵥ v = 0 := by
    simp only [v, Matrix.mulVec_sub, hxy, sub_self]
  suffices h0 : v = 0 from sub_eq_zero.mp h0
  by_contra hx0
  have hpos := hM.dotProduct_mulVec_pos hx0
  have hsym : v ⬝ᵥ (Dᵀ *ᵥ v) = v ⬝ᵥ (D *ᵥ v) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hsym] at hpos
  have hx0_dot : 0 = v ⬝ᵥ (((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - D) *ᵥ v) := by
    rw [hx, dotProduct_zero]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hx0_dot
  have hxx : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  linarith

private lemma existsUnique_unweighted_of_posDef {n_v : ℕ}
    {σs : Fin n_v → ℝ → ℝ} (hσs : ∀ i, IsSlopeRestrictedOnZeroOne (σs i))
    {D : Matrix (Fin n_v) (Fin n_v) ℝ}
    (hM : ((2 : ℝ) • (1 : Matrix (Fin n_v) (Fin n_v) ℝ) - D - Dᵀ).PosDef)
    (b : Fin n_v → ℝ) :
    ∃! w : Fin n_v → ℝ, ∀ i : Fin n_v, w i = σs i ((D *ᵥ w + b) i) := by
  let M : Matrix (Fin n_v) (Fin n_v) ℝ := (2 : ℝ) • 1 - D - Dᵀ
  let A₀ : Matrix (Fin n_v) (Fin n_v) ℝ := (2 : ℝ) • 1 - D
  have hA₀ : IsUnit A₀ := isUnit_two_smul_one_sub hM
  have hdet : IsUnit A₀.det := (Matrix.isUnit_iff_isUnit_det A₀).mp hA₀
  have hmul_inv : A₀ * A₀⁻¹ = 1 := Matrix.mul_nonsing_inv A₀ hdet
  have hinv_mul : A₀⁻¹ * A₀ = 1 := Matrix.nonsing_inv_mul A₀ hdet
  let wOfZ (z : EuclideanSpace ℝ (Fin n_v)) : Fin n_v → ℝ := A₀⁻¹ *ᵥ (WithLp.ofLp z + b)
  let vOfZ (z : EuclideanSpace ℝ (Fin n_v)) : Fin n_v → ℝ := D *ᵥ wOfZ z + b
  let cayley (z : EuclideanSpace ℝ (Fin n_v)) : EuclideanSpace ℝ (Fin n_v) :=
    WithLp.toLp 2 (fun i ↦ 2 * σs i (vOfZ z i) - vOfZ z i)
  have hwOfZ_eq : ∀ z : EuclideanSpace ℝ (Fin n_v), A₀ *ᵥ wOfZ z = WithLp.ofLp z + b := by
    intro z
    simp only [wOfZ, Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
  have hvOfZ_eq : ∀ z : EuclideanSpace ℝ (Fin n_v),
      vOfZ z = (2 : ℝ) • wOfZ z - WithLp.ofLp z := by
    intro z
    have hA : A₀ *ᵥ wOfZ z = (2 : ℝ) • wOfZ z - D *ᵥ wOfZ z := by
      simp [A₀, Matrix.sub_mulVec, Matrix.smul_mulVec]
    have h1 := hwOfZ_eq z
    rw [hA] at h1
    ext i
    have hi := congrFun h1 i
    simp only [vOfZ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  obtain ⟨μ, hμ_pos, hμ_le⟩ := exists_pos_mul_dotProduct_le_of_posDef hM
  let C : ℝ := (∑ i : Fin n_v, ∑ j : Fin n_v, A₀ i j ^ 2) + 1
  have hC_pos : 0 < C := by positivity
  let α : ℝ := min (1 / 2) (2 * μ / C)
  have hα_pos : 0 < α := lt_min (by norm_num) (div_pos (mul_pos zero_lt_two hμ_pos) hC_pos)
  have hα_le_half : α ≤ 1 / 2 := min_le_left _ _
  have hα_le_ratio : α ≤ 2 * μ / C := min_le_right _ _
  let K : ℝ≥0 := ⟨Real.sqrt (1 - α), Real.sqrt_nonneg _⟩
  have hK_lt : K < 1 := by
    change Real.sqrt (1 - α) < 1
    exact (Real.sqrt_lt' zero_lt_one).mpr (by norm_num; linarith)
  have hcontract : ContractingWith K cayley := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
    let dz : Fin n_v → ℝ := WithLp.ofLp z₁ - WithLp.ofLp z₂
    let dw : Fin n_v → ℝ := wOfZ z₁ - wOfZ z₂
    let dv : Fin n_v → ℝ := vOfZ z₁ - vOfZ z₂
    have hdz_eq : dz = A₀ *ᵥ dw := by
      simp only [dz, dw, Matrix.mulVec_sub, hwOfZ_eq]
      ext i
      simp
    have hdv_eq : dv = D *ᵥ dw := by
      simp only [dv, dw, vOfZ, Matrix.mulVec_sub]
      ext i
      simp
    have hdz_sub : dz = (2 : ℝ) • dw - dv := by
      rw [hdz_eq, hdv_eq]
      simp [A₀, Matrix.sub_mulVec, Matrix.smul_mulVec]
    have hdiff_sq : dz ⬝ᵥ dz - dv ⬝ᵥ dv = 2 * (dw ⬝ᵥ (M *ᵥ dw)) := by
      rw [hdz_sub]
      have hsym : dw ⬝ᵥ (Dᵀ *ᵥ dw) = dw ⬝ᵥ (D *ᵥ dw) := by
        rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
      have hcomm : (D *ᵥ dw) ⬝ᵥ dw = dw ⬝ᵥ (D *ᵥ dw) := dotProduct_comm _ _
      simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym, hdv_eq, hcomm]
      ring
    have hdz_nonneg : 0 ≤ dz ⬝ᵥ dz := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (dz i)
    have hfrob : (A₀ *ᵥ dw) ⬝ᵥ (A₀ *ᵥ dw) ≤ C * (dw ⬝ᵥ dw) := by
      have h1 := dotProduct_mulVec_self_le A₀ dw
      have hdw_nn : 0 ≤ dw ⬝ᵥ dw := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (dw i)
      have hcle : ∑ i : Fin n_v, ∑ j : Fin n_v, A₀ i j ^ 2 ≤ C := le_add_of_nonneg_right zero_le_one
      exact h1.trans (mul_le_mul_of_nonneg_right hcle hdw_nn)
    have hlower : α * (dz ⬝ᵥ dz) ≤ dz ⬝ᵥ dz - dv ⬝ᵥ dv := by
      rw [hdiff_sq]
      calc α * (dz ⬝ᵥ dz)
          ≤ (2 * μ / C) * (dz ⬝ᵥ dz) := mul_le_mul_of_nonneg_right hα_le_ratio hdz_nonneg
        _ ≤ (2 * μ / C) * (C * (dw ⬝ᵥ dw)) := by
          gcongr; exact hdz_eq ▸ hfrob
        _ = 2 * (μ * (dw ⬝ᵥ dw)) := by
          field_simp [hC_pos.ne']
        _ ≤ 2 * (dw ⬝ᵥ (M *ᵥ dw)) := mul_le_mul_of_nonneg_left (hμ_le dw) zero_le_two
    have hdv_le : dv ⬝ᵥ dv ≤ (1 - α) * (dz ⬝ᵥ dz) := by linarith
    have hdist_sq : dist (cayley z₁) (cayley z₂) ^ 2 ≤ (K * dist z₁ z₂) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, mul_pow, EuclideanSpace.dist_sq_eq]
      have hK_sq : (K : ℝ) ^ 2 = 1 - α := Real.sq_sqrt (by linarith)
      rw [hK_sq]
      have hsum_le : ∑ i : Fin n_v, dist (cayley z₁ i) (cayley z₂ i) ^ 2 ≤ dv ⬝ᵥ dv := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Real.dist_eq, sq_abs]
        have hstep := (hσs i).abs_two_mul_sub_le (vOfZ z₁ i) (vOfZ z₂ i)
        rw [← sq_le_sq] at hstep
        have hsq_eq :
            (2 * σs i (vOfZ z₁ i) - vOfZ z₁ i - (2 * σs i (vOfZ z₂ i) - vOfZ z₂ i)) ^ 2 =
              (2 * (σs i (vOfZ z₁ i) - σs i (vOfZ z₂ i)) - (vOfZ z₁ i - vOfZ z₂ i)) ^ 2 := by
          ring
        simpa [cayley, dv, hsq_eq, sq] using hstep
      have hdz_dist : dz ⬝ᵥ dz = ∑ i : Fin n_v, dist (z₁ i) (z₂ i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [dz, Real.dist_eq, sq]
      exact hsum_le.trans (hdv_le.trans_eq (by rw [hdz_dist]))
    exact le_of_sq_le_sq hdist_sq (mul_nonneg K.coe_nonneg dist_nonneg)
  have hfix_iff : ∀ z : EuclideanSpace ℝ (Fin n_v),
      Function.IsFixedPt cayley z ↔ ∀ i : Fin n_v, wOfZ z i = σs i ((D *ᵥ wOfZ z + b) i) := by
    intro z
    rw [Function.IsFixedPt, WithLp.ext_iff, funext_iff]
    refine forall_congr' fun i ↦ ?_
    have hv := congrFun (hvOfZ_eq z) i
    simp only [vOfZ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hv
    simp only [cayley]
    constructor <;> intro hi <;> linarith
  let zStar := hcontract.fixedPoint cayley
  refine ⟨wOfZ zStar, (hfix_iff zStar).mp hcontract.fixedPoint_isFixedPt, fun w hw ↦ ?_⟩
  let z : EuclideanSpace ℝ (Fin n_v) := WithLp.toLp 2 (A₀ *ᵥ w - b)
  have hw_eq : wOfZ z = w := by
    simp only [wOfZ, z, sub_add_cancel, Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]
  have hz_fix : Function.IsFixedPt cayley z := (hfix_iff z).mpr (by simpa [hw_eq] using hw)
  have hz_eq : z = zStar := hcontract.fixedPoint_unique hz_fix
  rw [← hw_eq, hz_eq]

/-- General equilibrium-layer well-posedness via Banach contraction on `EuclideanSpace ℝ (Fin n_v)`
whenever there exists a positive diagonal matrix `diag Λ` (`∀ i, 0 < Λ i`) such that
`2 • diag Λ - diag Λ * D₁₁ - D₁₁ᵀ * diag Λ` is positive definite. -/
theorem isWellPosed_of_posDef_diagSub {n_x n_v n_u n_y : ℕ}
    (net : RecurrentEquilibriumNet n_x n_v n_u n_y)
    (Λ : Fin n_v → ℝ) (hΛ : ∀ i, 0 < Λ i)
    (hM : ((2 : ℝ) • Matrix.diagonal Λ - Matrix.diagonal Λ * net.D₁₁ -
      net.D₁₁ᵀ * Matrix.diagonal Λ).PosDef) :
    net.IsWellPosed := by
  let s : Fin n_v → ℝ := fun i ↦ Real.sqrt (Λ i)
  let sInv : Fin n_v → ℝ := fun i ↦ (s i)⁻¹
  have hs_pos : ∀ i, 0 < s i := fun i ↦ Real.sqrt_pos.mpr (hΛ i)
  have hs_mul_self : ∀ i, s i * s i = Λ i := fun i ↦ Real.mul_self_sqrt (hΛ i).le
  have hs_inv : ∀ i, sInv i * s i = 1 := fun i ↦ inv_mul_cancel₀ (hs_pos i).ne'
  have hs_mul_inv : ∀ i, s i * sInv i = 1 := fun i ↦ mul_inv_cancel₀ (hs_pos i).ne'
  let S : Matrix (Fin n_v) (Fin n_v) ℝ := Matrix.diagonal s
  let SInv : Matrix (Fin n_v) (Fin n_v) ℝ := Matrix.diagonal sInv
  have hSS : S * S = Matrix.diagonal Λ := by
    ext i j
    by_cases hij : i = j <;> simp [S, hij, hs_mul_self]
  have hSInvS : SInv * S = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [S, SInv, hij, hs_inv, Matrix.one_apply]
  have hSSInv : S * SInv = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [S, SInv, hij, hs_mul_inv, Matrix.one_apply]
  let σs : Fin n_v → ℝ → ℝ := fun i u ↦ s i * net.act (sInv i * u)
  have hσs : ∀ i, IsSlopeRestrictedOnZeroOne (σs i) := by
    intro i
    simpa [σs] using net.hact.comp_affine (hs_pos i).le (inv_nonneg.mpr (hs_pos i).le)
      (hs_mul_inv i).le 0
  let Dtilde : Matrix (Fin n_v) (Fin n_v) ℝ := S * net.D₁₁ * SInv
  have hMtilde_eq : (2 : ℝ) • (1 : Matrix (Fin n_v) (Fin n_v) ℝ) - Dtilde - Dtildeᵀ =
      star SInv * ((2 : ℝ) • Matrix.diagonal Λ - Matrix.diagonal Λ * net.D₁₁ -
        net.D₁₁ᵀ * Matrix.diagonal Λ) * SInv := by
    have hS_t : Sᵀ = S := Matrix.diagonal_transpose s
    have hSInv_t : SInvᵀ = SInv := Matrix.diagonal_transpose sInv
    have hstar : star SInv = SInv := hSInv_t
    rw [hstar, ← hSS]
    have h1 : SInv * ((2 : ℝ) • (S * S)) * SInv =
        (2 : ℝ) • (1 : Matrix (Fin n_v) (Fin n_v) ℝ) := by
      calc SInv * ((2 : ℝ) • (S * S)) * SInv
          = (2 : ℝ) • ((SInv * S) * (S * SInv)) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
        _ = (2 : ℝ) • (1 : Matrix (Fin n_v) (Fin n_v) ℝ) := by rw [hSInvS, hSSInv, mul_one]
    have h2 : SInv * ((S * S) * net.D₁₁) * SInv = Dtilde := by
      calc SInv * ((S * S) * net.D₁₁) * SInv
          = (SInv * S) * S * net.D₁₁ * SInv := by simp only [Matrix.mul_assoc]
        _ = Dtilde := by rw [hSInvS, one_mul]
    have h3 : SInv * (net.D₁₁ᵀ * (S * S)) * SInv = Dtildeᵀ := by
      have hdt : Dtildeᵀ = SInv * net.D₁₁ᵀ * S := by
        simp [Dtilde, Matrix.transpose_mul, hS_t, hSInv_t, Matrix.mul_assoc]
      calc SInv * (net.D₁₁ᵀ * (S * S)) * SInv
          = SInv * net.D₁₁ᵀ * S * (S * SInv) := by simp only [Matrix.mul_assoc]
        _ = Dtildeᵀ := by rw [hSSInv, mul_one, hdt]
    simp only [Matrix.mul_sub, Matrix.sub_mul, h1, h2, h3]
  have hSInv_unit : IsUnit SInv :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ isUnit_iff_ne_zero.mpr
      (inv_ne_zero (hs_pos i).ne'))
  have hMtilde : ((2 : ℝ) • (1 : Matrix (Fin n_v) (Fin n_v) ℝ) - Dtilde - Dtildeᵀ).PosDef := by
    rw [hMtilde_eq]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hSInv_unit).mpr hM
  rw [isWellPosed_iff]
  intro x u
  let b : Fin n_v → ℝ := net.C₁ *ᵥ x + net.D₁₂ *ᵥ u + net.bv
  let btilde : Fin n_v → ℝ := S *ᵥ b
  obtain ⟨wtilde, hwtilde, hwtilde_uniq⟩ := existsUnique_unweighted_of_posDef hσs hMtilde btilde
  have hequiv : ∀ w : Fin n_v → ℝ,
      net.IsEquilibrium x u w ↔
        ∀ i : Fin n_v, (S *ᵥ w) i = σs i ((Dtilde *ᵥ (S *ᵥ w) + btilde) i) := by
    intro w
    rw [isEquilibrium_iff]
    refine forall_congr' fun i ↦ ?_
    have hDw : (Dtilde *ᵥ (S *ᵥ w) + btilde) i = s i * (net.D₁₁ *ᵥ w + b) i := by
      have hmul : Dtilde *ᵥ (S *ᵥ w) = S *ᵥ (net.D₁₁ *ᵥ w) := by
        simp only [Dtilde, Matrix.mulVec_mulVec, Matrix.mul_assoc, hSInvS, mul_one]
      rw [Pi.add_apply, hmul]
      simp only [S, btilde, Matrix.mulVec_diagonal, Pi.add_apply]
      ring
    simp only [S, Matrix.mulVec_diagonal, σs, hDw, ← mul_assoc, hs_inv i, one_mul]
    have harg : (net.D₁₁ *ᵥ w + b) i =
        (net.D₁₁ *ᵥ w + net.C₁ *ᵥ x + net.D₁₂ *ᵥ u + net.bv) i := by
      simp only [b, add_assoc]
    rw [harg]
    exact ⟨fun h ↦ by rw [h], fun h ↦ mul_left_cancel₀ (hs_pos i).ne' h⟩
  refine ⟨SInv *ᵥ wtilde, (hequiv _).mpr ?_, fun w hw ↦ ?_⟩
  · have hSw : S *ᵥ (SInv *ᵥ wtilde) = wtilde := by
      rw [Matrix.mulVec_mulVec, hSSInv, Matrix.one_mulVec]
    simpa [hSw] using hwtilde
  · have hSw : S *ᵥ w = wtilde := hwtilde_uniq (S *ᵥ w) ((hequiv w).mp hw)
    calc w = (SInv * S) *ᵥ w := by rw [hSInvS, Matrix.one_mulVec]
      _ = SInv *ᵥ (S *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = SInv *ᵥ wtilde := by rw [hSw]

/-- Global Lipschitz continuity of the equilibrium map `(x, u) ↦ w*(x, u)` on
`EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u)` under the diagonal-scaled LMI. -/
theorem lipschitz_equilibrium_of_posDef_diagSub {n_x n_v n_u n_y : ℕ}
    (net : RecurrentEquilibriumNet n_x n_v n_u n_y)
    (Λ : Fin n_v → ℝ) (hΛ : ∀ i, 0 < Λ i)
    (hM : ((2 : ℝ) • Matrix.diagonal Λ - Matrix.diagonal Λ * net.D₁₁ -
      net.D₁₁ᵀ * Matrix.diagonal Λ).PosDef)
    (hwp : net.IsWellPosed := net.isWellPosed_of_posDef_diagSub Λ hΛ hM) :
    ∃ L : ℝ≥0, LipschitzWith L
      (fun p : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) ↦
        (WithLp.toLp 2 (net.equilibrium hwp (WithLp.ofLp p.1) (WithLp.ofLp p.2)) :
          EuclideanSpace ℝ (Fin n_v))) := by
  let M : Matrix (Fin n_v) (Fin n_v) ℝ :=
    (2 : ℝ) • Matrix.diagonal Λ - Matrix.diagonal Λ * net.D₁₁ - net.D₁₁ᵀ * Matrix.diagonal Λ
  obtain ⟨μ, hμ_pos, hμ_le⟩ := exists_pos_mul_dotProduct_le_of_posDef hM
  let cΛ : ℝ := ∑ i : Fin n_v, Λ i ^ 2
  let cC₁ : ℝ := ∑ i : Fin n_v, ∑ j : Fin n_x, net.C₁ i j ^ 2
  let cD₁₂ : ℝ := ∑ i : Fin n_v, ∑ j : Fin n_u, net.D₁₂ i j ^ 2
  let Lval : ℝ := Real.sqrt (8 * cΛ * (cC₁ + cD₁₂) / μ ^ 2)
  refine ⟨⟨Lval, Real.sqrt_nonneg _⟩, LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_⟩
  let x₁ : Fin n_x → ℝ := WithLp.ofLp p₁.1
  let u₁ : Fin n_u → ℝ := WithLp.ofLp p₁.2
  let x₂ : Fin n_x → ℝ := WithLp.ofLp p₂.1
  let u₂ : Fin n_u → ℝ := WithLp.ofLp p₂.2
  let w₁ : Fin n_v → ℝ := net.equilibrium hwp x₁ u₁
  let w₂ : Fin n_v → ℝ := net.equilibrium hwp x₂ u₂
  let v₁ : Fin n_v → ℝ := net.D₁₁ *ᵥ w₁ + net.C₁ *ᵥ x₁ + net.D₁₂ *ᵥ u₁ + net.bv
  let v₂ : Fin n_v → ℝ := net.D₁₁ *ᵥ w₂ + net.C₁ *ᵥ x₂ + net.D₁₂ *ᵥ u₂ + net.bv
  have hw₁ : ∀ i, w₁ i = net.act (v₁ i) := net.isEquilibrium_equilibrium hwp x₁ u₁
  have hw₂ : ∀ i, w₂ i = net.act (v₂ i) := net.isEquilibrium_equilibrium hwp x₂ u₂
  have hiqc := neuronLayer_incremental_iqc net.hact (fun i ↦ (hΛ i).le) v₁ v₂
  let dw : Fin n_v → ℝ := w₁ - w₂
  let dx : Fin n_x → ℝ := x₁ - x₂
  let du : Fin n_u → ℝ := u₁ - u₂
  let rhs : Fin n_v → ℝ := net.C₁ *ᵥ dx + net.D₁₂ *ᵥ du
  have hdv : ∀ i, v₁ i - v₂ i = (net.D₁₁ *ᵥ dw) i + rhs i := by
    intro i
    simp only [v₁, v₂, dw, dx, du, rhs, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply]
    ring
  have hMdw : dw ⬝ᵥ (M *ᵥ dw) =
      2 * (dw ⬝ᵥ (Matrix.diagonal Λ *ᵥ dw)) -
        2 * (dw ⬝ᵥ (Matrix.diagonal Λ *ᵥ (net.D₁₁ *ᵥ dw))) := by
    have hsym : dw ⬝ᵥ ((net.D₁₁ᵀ * Matrix.diagonal Λ) *ᵥ dw) =
        dw ⬝ᵥ (Matrix.diagonal Λ *ᵥ (net.D₁₁ *ᵥ dw)) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
      conv_rhs => rw [dotProduct_mulVec, ← diagonal_transpose Λ, vecMul_transpose]
    simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, Matrix.mulVec_mulVec, hsym]
    ring
  have hiqc_rw : 0 ≤ -(dw ⬝ᵥ (M *ᵥ dw)) + 2 * (dw ⬝ᵥ (Matrix.diagonal Λ *ᵥ rhs)) := by
    have hsum_eq : 2 * ∑ i : Fin n_v,
        Λ i * ((net.act (v₁ i) - net.act (v₂ i)) *
          ((v₁ i - v₂ i) - (net.act (v₁ i) - net.act (v₂ i)))) =
        -(dw ⬝ᵥ (M *ᵥ dw)) + 2 * (dw ⬝ᵥ (Matrix.diagonal Λ *ᵥ rhs)) := by
      rw [hMdw]
      simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hw₁ i, ← hw₂ i, hdv i]
      simp only [dw, Pi.sub_apply]
      ring
    linarith
  have hμdw : μ * (dw ⬝ᵥ dw) ≤ 2 * (dw ⬝ᵥ (Matrix.diagonal Λ *ᵥ rhs)) :=
    (hμ_le dw).trans (by linarith)
  have hcs : (dw ⬝ᵥ (Matrix.diagonal Λ *ᵥ rhs)) ^ 2 ≤
      (dw ⬝ᵥ dw) * (∑ i : Fin n_v, (Λ i * rhs i) ^ 2) := by
    simpa [dotProduct, Matrix.mulVec_diagonal, ← sq] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ dw (fun i ↦ Λ i * rhs i)
  have hdw_sq : μ ^ 2 * (dw ⬝ᵥ dw) ≤ 4 * ∑ i : Fin n_v, (Λ i * rhs i) ^ 2 := by
    have hdw_nn : 0 ≤ dw ⬝ᵥ dw := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (dw i)
    rcases eq_or_lt_of_le hdw_nn with hzero | hpos
    · rw [← hzero, mul_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    · have hsq1 : (μ * (dw ⬝ᵥ dw)) ^ 2 ≤ (2 * (dw ⬝ᵥ (Matrix.diagonal Λ *ᵥ rhs))) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hμ_pos.le hdw_nn) hμdw 2
      have hsq2 : (2 * (dw ⬝ᵥ (Matrix.diagonal Λ *ᵥ rhs))) ^ 2 ≤
          (dw ⬝ᵥ dw) * (4 * ∑ i : Fin n_v, (Λ i * rhs i) ^ 2) := by
        nlinarith [hcs]
      have hsq3 : (dw ⬝ᵥ dw) * (μ ^ 2 * (dw ⬝ᵥ dw)) ≤
          (dw ⬝ᵥ dw) * (4 * ∑ i : Fin n_v, (Λ i * rhs i) ^ 2) := by
        have heq : (dw ⬝ᵥ dw) * (μ ^ 2 * (dw ⬝ᵥ dw)) = (μ * (dw ⬝ᵥ dw)) ^ 2 := by ring
        rw [heq]
        exact hsq1.trans hsq2
      exact le_of_mul_le_mul_left hsq3 hpos
  have hrhs_bound : ∑ i : Fin n_v, (Λ i * rhs i) ^ 2 ≤
      2 * cΛ * (cC₁ * (dx ⬝ᵥ dx) + cD₁₂ * (du ⬝ᵥ du)) := by
    have h1 : ∑ i : Fin n_v, (Λ i * rhs i) ^ 2 ≤ cΛ * (rhs ⬝ᵥ rhs) := by
      simp only [dotProduct]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_pow, sq (rhs i)]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (rhs j)) (Finset.mem_univ i))
        (sq_nonneg _)
    have h2 : rhs ⬝ᵥ rhs ≤ 2 * ((net.C₁ *ᵥ dx) ⬝ᵥ (net.C₁ *ᵥ dx) +
        (net.D₁₂ *ᵥ du) ⬝ᵥ (net.D₁₂ *ᵥ du)) := by
      simp only [dotProduct, rhs, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      nlinarith [sq_nonneg ((net.C₁ *ᵥ dx) i - (net.D₁₂ *ᵥ du) i)]
    have h3 := dotProduct_mulVec_self_le net.C₁ dx
    have h4 := dotProduct_mulVec_self_le net.D₁₂ du
    have hcΛ_nn : 0 ≤ cΛ := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    calc ∑ i : Fin n_v, (Λ i * rhs i) ^ 2
        ≤ cΛ * (rhs ⬝ᵥ rhs) := h1
      _ ≤ cΛ * (2 * (cC₁ * (dx ⬝ᵥ dx) + cD₁₂ * (du ⬝ᵥ du))) :=
        mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_left (add_le_add h3 h4) zero_le_two)) hcΛ_nn
      _ = 2 * cΛ * (cC₁ * (dx ⬝ᵥ dx) + cD₁₂ * (du ⬝ᵥ du)) := by ring
  have hdx_dist : dx ⬝ᵥ dx ≤ dist p₁ p₂ ^ 2 := by
    have h1 : dx ⬝ᵥ dx = dist p₁.1 p₂.1 ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [dx, x₁, x₂, Real.dist_eq, sq]
    rw [h1]
    exact pow_le_pow_left₀ dist_nonneg (le_max_left _ _) 2
  have hdu_dist : du ⬝ᵥ du ≤ dist p₁ p₂ ^ 2 := by
    have h1 : du ⬝ᵥ du = dist p₁.2 p₂.2 ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [du, u₁, u₂, Real.dist_eq, sq]
    rw [h1]
    exact pow_le_pow_left₀ dist_nonneg (le_max_right _ _) 2
  have hdist_sq : dist (WithLp.toLp 2 w₁ : EuclideanSpace ℝ (Fin n_v)) (WithLp.toLp 2 w₂) ^ 2 ≤
      (Lval * dist p₁ p₂) ^ 2 := by
    have hw_dist : dist (WithLp.toLp 2 w₁ : EuclideanSpace ℝ (Fin n_v)) (WithLp.toLp 2 w₂) ^ 2 =
        dw ⬝ᵥ dw := by
      rw [EuclideanSpace.dist_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [dw, Real.dist_eq, sq]
    rw [hw_dist, mul_pow]
    have hLsq : Lval ^ 2 = 8 * cΛ * (cC₁ + cD₁₂) / μ ^ 2 := by
      apply Real.sq_sqrt
      positivity
    rw [hLsq, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hμ_pos)]
    have : 0 ≤ cΛ := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have : 0 ≤ cC₁ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have : 0 ≤ cD₁₂ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    calc (dw ⬝ᵥ dw) * μ ^ 2
        = μ ^ 2 * (dw ⬝ᵥ dw) := mul_comm _ _
      _ ≤ 4 * ∑ i : Fin n_v, (Λ i * rhs i) ^ 2 := hdw_sq
      _ ≤ 4 * (2 * cΛ * (cC₁ * (dx ⬝ᵥ dx) + cD₁₂ * (du ⬝ᵥ du))) :=
        mul_le_mul_of_nonneg_left hrhs_bound (by norm_num)
      _ ≤ 4 * (2 * cΛ * (cC₁ * dist p₁ p₂ ^ 2 + cD₁₂ * dist p₁ p₂ ^ 2)) := by
        gcongr
      _ = 8 * cΛ * (cC₁ + cD₁₂) * dist p₁ p₂ ^ 2 := by ring
  exact le_of_sq_le_sq hdist_sq (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)

private lemma lipschitz_linear_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ L : ℝ≥0, LipschitzWith L
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        (WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) : EuclideanSpace ℝ (Fin m))) := by
  let c : ℝ := ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2
  refine ⟨⟨Real.sqrt c, Real.sqrt_nonneg _⟩, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
  have hdist_sq : dist (WithLp.toLp 2 (A *ᵥ WithLp.ofLp x₁) : EuclideanSpace ℝ (Fin m))
      (WithLp.toLp 2 (A *ᵥ WithLp.ofLp x₂)) ^ 2 ≤ (Real.sqrt c * dist x₁ x₂) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.dist_sq_eq]
    have h1 : (∑ i : Fin m, dist ((A *ᵥ WithLp.ofLp x₁) i) ((A *ᵥ WithLp.ofLp x₂) i) ^ 2) =
        (A *ᵥ (WithLp.ofLp x₁ - WithLp.ofLp x₂)) ⬝ᵥ
          (A *ᵥ (WithLp.ofLp x₁ - WithLp.ofLp x₂)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.mulVec_sub, Real.dist_eq, sq]
    have h2 : (WithLp.ofLp x₁ - WithLp.ofLp x₂) ⬝ᵥ (WithLp.ofLp x₁ - WithLp.ofLp x₂) =
        ∑ i : Fin n, dist (x₁ i) (x₂ i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.dist_eq, sq]
    rw [h1, ← h2]
    exact dotProduct_mulVec_self_le A (WithLp.ofLp x₁ - WithLp.ofLp x₂)
  exact le_of_sq_le_sq hdist_sq (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)

private lemma lipschitz_readout_of_lipschitz_equilibrium {n_x n_v n_u n_z : ℕ}
    (Mx : Matrix (Fin n_z) (Fin n_x) ℝ) (Mw : Matrix (Fin n_z) (Fin n_v) ℝ)
    (Mu : Matrix (Fin n_z) (Fin n_u) ℝ) (bz : Fin n_z → ℝ)
    (wMap : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_v))
    {Lw : ℝ≥0} (hw : LipschitzWith Lw wMap) :
    ∃ L : ℝ≥0, LipschitzWith L
      (fun p : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) ↦
        (WithLp.toLp 2
          (Mx *ᵥ WithLp.ofLp p.1 + Mw *ᵥ WithLp.ofLp (wMap p) + Mu *ᵥ WithLp.ofLp p.2 + bz) :
          EuclideanSpace ℝ (Fin n_z))) := by
  obtain ⟨Lx, hLx⟩ := lipschitz_linear_mulVec Mx
  obtain ⟨LwM, hLwM⟩ := lipschitz_linear_mulVec Mw
  obtain ⟨Lu, hLu⟩ := lipschitz_linear_mulVec Mu
  have hfst : LipschitzWith (1 : ℝ≥0)
      (Prod.fst : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) →
        EuclideanSpace ℝ (Fin n_x)) :=
    LipschitzWith.prod_fst
  have hsnd : LipschitzWith (1 : ℝ≥0)
      (Prod.snd : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) →
        EuclideanSpace ℝ (Fin n_u)) :=
    LipschitzWith.prod_snd
  have h1 := hLx.comp hfst
  have h2 := hLwM.comp hw
  have h3 := hLu.comp hsnd
  have hconst : LipschitzWith (0 : ℝ≥0)
      (fun _ : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) ↦
        (WithLp.toLp 2 bz : EuclideanSpace ℝ (Fin n_z))) :=
    LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp
  have hsum := ((h1.add h2).add h3).add hconst
  refine ⟨Lx * 1 + LwM * Lw + Lu * 1 + 0, ?_⟩
  convert hsum using 1
  ext p i
  simp

/-- Global Lipschitz continuity of the single-step state map `net.nextState hwp` on
`EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u)` under the diagonal-scaled LMI. -/
theorem lipschitz_nextState_of_posDef_diagSub {n_x n_v n_u n_y : ℕ}
    (net : RecurrentEquilibriumNet n_x n_v n_u n_y)
    (Λ : Fin n_v → ℝ) (hΛ : ∀ i, 0 < Λ i)
    (hM : ((2 : ℝ) • Matrix.diagonal Λ - Matrix.diagonal Λ * net.D₁₁ -
      net.D₁₁ᵀ * Matrix.diagonal Λ).PosDef)
    (hwp : net.IsWellPosed := net.isWellPosed_of_posDef_diagSub Λ hΛ hM) :
    ∃ L : ℝ≥0, LipschitzWith L
      (fun p : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) ↦
        (WithLp.toLp 2 (net.nextState hwp (WithLp.ofLp p.1) (WithLp.ofLp p.2)) :
          EuclideanSpace ℝ (Fin n_x))) := by
  obtain ⟨Lw, hw⟩ := net.lipschitz_equilibrium_of_posDef_diagSub Λ hΛ hM hwp
  simpa [nextState_apply] using
    lipschitz_readout_of_lipschitz_equilibrium net.A net.B₁ net.B₂ net.bx _ hw

/-- Global Lipschitz continuity of the single-step output map `net.output hwp` on
`EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u)` under the diagonal-scaled LMI. -/
theorem lipschitz_output_of_posDef_diagSub {n_x n_v n_u n_y : ℕ}
    (net : RecurrentEquilibriumNet n_x n_v n_u n_y)
    (Λ : Fin n_v → ℝ) (hΛ : ∀ i, 0 < Λ i)
    (hM : ((2 : ℝ) • Matrix.diagonal Λ - Matrix.diagonal Λ * net.D₁₁ -
      net.D₁₁ᵀ * Matrix.diagonal Λ).PosDef)
    (hwp : net.IsWellPosed := net.isWellPosed_of_posDef_diagSub Λ hΛ hM) :
    ∃ L : ℝ≥0, LipschitzWith L
      (fun p : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) ↦
        (WithLp.toLp 2 (net.output hwp (WithLp.ofLp p.1) (WithLp.ofLp p.2)) :
          EuclideanSpace ℝ (Fin n_y))) := by
  obtain ⟨Lw, hw⟩ := net.lipschitz_equilibrium_of_posDef_diagSub Λ hΛ hM hwp
  simpa [output_apply] using
    lipschitz_readout_of_lipschitz_equilibrium net.C₂ net.D₂₁ net.D₂₂ net.by_ _ hw

end WellPosednessLMI

end RecurrentEquilibriumNet

/-! ### 6. Concrete `Fin 2` Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: a concrete `Fin 2` non-acyclic ReLU REN satisfying the well-posedness LMI
and hence admitting a unique equilibrium for every state and input. -/
theorem exists_ren_isWellPosed_finTwo :
    ∃ net : RecurrentEquilibriumNet 2 2 2 2,
      net.act = Real.relu ∧ ¬ net.IsAcyclic ∧ net.IsWellPosed := by
  let D11 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = j then (1 / 4 : ℝ) else if i = 0 then (1 / 2 : ℝ) else (-1 / 2 : ℝ)
  let net : RecurrentEquilibriumNet 2 2 2 2 :=
    { A := 1
      B₁ := 1
      B₂ := 1
      C₁ := 1
      D₁₁ := D11
      D₁₂ := 1
      C₂ := 1
      D₂₁ := 1
      D₂₂ := 0
      bx := 0
      bv := 0
      by_ := 0
      act := Real.relu
      hact := isSlopeRestrictedOnZeroOne_relu }
  have hnot_acyc : ¬ net.IsAcyclic := by
    intro hacyc
    have h01 := hacyc 0 1 (by decide)
    norm_num [net, D11] at h01
  have hM_eq : (2 : ℝ) • Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) -
      Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) * net.D₁₁ -
      net.D₁₁ᵀ * Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) =
      (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [net, D11, Function.swap] <;> norm_num
  have hM : ((2 : ℝ) • Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) -
      Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) * net.D₁₁ -
      net.D₁₁ᵀ * Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ))).PosDef := by
    rw [hM_eq]
    exact Matrix.PosDef.one.smul (by norm_num)
  exact ⟨net, rfl, hnot_acyc,
    net.isWellPosed_of_posDef_diagSub (fun _ ↦ 1) (fun _ ↦ zero_lt_one) hM⟩

/-- Negative witness: a `Fin 2` ReLU REN with `D₁₁ = 2 • 1` has multiple distinct equilibria at
`(x, u) = (0, 0)` and is therefore not well-posed. -/
theorem exists_ren_not_isEquilibrium_unique_finTwo :
    ∃ (net : RecurrentEquilibriumNet 2 2 2 2) (x u w₁ w₂ : Fin 2 → ℝ),
      net.act = Real.relu ∧ net.D₁₁ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      net.IsEquilibrium x u w₁ ∧ net.IsEquilibrium x u w₂ ∧ w₁ ≠ w₂ ∧ ¬ net.IsWellPosed := by
  let net : RecurrentEquilibriumNet 2 2 2 2 :=
    { A := 0
      B₁ := 0
      B₂ := 0
      C₁ := 0
      D₁₁ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      D₁₂ := 0
      C₂ := 0
      D₂₁ := 0
      D₂₂ := 0
      bx := 0
      bv := fun _ ↦ -1
      by_ := 0
      act := Real.relu
      hact := isSlopeRestrictedOnZeroOne_relu }
  let w₁ : Fin 2 → ℝ := 0
  let w₂ : Fin 2 → ℝ := fun _ ↦ 1
  have hw₁ : net.IsEquilibrium 0 0 w₁ := by
    intro i
    fin_cases i <;> simp [net, w₁, Real.relu_def]
  have hw₂ : net.IsEquilibrium 0 0 w₂ := by
    intro i
    fin_cases i <;> simp [net, w₂, Real.relu_def, Matrix.smul_mulVec] <;> norm_num
  have hne : w₁ ≠ w₂ := by
    intro h
    have h0 := congrFun h 0
    norm_num [w₁, w₂] at h0
  have hnot_wp : ¬ net.IsWellPosed := by
    intro hwp
    obtain ⟨w, _, hw_uniq⟩ := hwp 0 0
    exact hne ((hw_uniq w₁ hw₁).trans (hw_uniq w₂ hw₂).symm)
  exact ⟨net, 0, 0, w₁, w₂, rfl, rfl, hw₁, hw₂, hne, hnot_wp⟩

/-- Sharpness witness: when `D₁₁ = 2 • 1`, the well-posedness LMI fails for every positive
diagonal scaling `Λ : Fin 2 → ℝ`. -/
theorem not_posDef_diagSub_two_smul_one_finTwo (Λ : Fin 2 → ℝ) (hΛ : ∀ i, 0 < Λ i) :
    ¬ ((2 : ℝ) • Matrix.diagonal Λ -
      Matrix.diagonal Λ * ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) -
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ * Matrix.diagonal Λ).PosDef := by
  intro hM
  have hdiag := hM.diag_pos (i := 0)
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.mul_smul,
    Matrix.mul_one, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
    smul_eq_mul] at hdiag
  linarith [hΛ 0]

end Witnesses

end PaperLib.Optimization
