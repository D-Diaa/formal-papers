module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Optimization.Convex.NormedConvexDuality
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Probability.Decision.OnlineRegret.Hedge
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Analysis.Convex.StdSimplex
public import TauCeti.InformationTheory.KullbackLeibler.Finite

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Follow-The-Regularized-Leader, Hedge, and Online Gradient Descent Regret Bounds

Foundational regret bounds and online-to-batch conversions in online convex optimization over normed
spaces, finite probability simplices, and Hilbert spaces:

1. **Online Convex Optimization & Regret API**: `onlineRegret`, `linearizedRegret` over
   `StrongDual ℝ E`, `innerLinearizedRegret`, and supporting-hyperplane linearization.
2. **Be-The-Leader (BTL) Induction & General FTRL Regret**: `beTheLeader_zeroPlus_lemma`,
   `ftrlObjective`, `IsFTRLSequence`, `ftrlIterate`, `ftrl_stronglyConvex_regret_bound`, and
   `ftrl_convex_regret_bound`.
3. **Negative-Entropy FTRL, Pinsker & Hedge**: `hoeffding_mgf_bound`, `pinsker_finite_simplex`,
   `strongConvexOn_l1_negEntropy`, bridges to `ProbabilityTheory.hedgeWeight` /
   `ProbabilityTheory.externalRegret`, `hedge_multiplicativeWeights_regret_le`, and
   `hedge_multiplicativeWeights_regret_sqrtLogK`.
4. **Online Gradient Descent**: Pythagorean inequalities for `Optimization.metricProj` and
   submodules, `onlineGradientDescent_zinkevich_regret`, and
   `onlineGradientDescent_stronglyConvex_regret`.
5. **Online-to-Batch Conversion**: `averagedIterate`, `pastSampleFiltration`,
   `onlineToBatch_convex_excessRisk`, and `onlineToBatch_expected_excessRisk` (concrete
   non-vacuity and sharpness witnesses on `Fin 2`, `ℝ`, and infinite i.i.d. Bernoulli product
   spaces are `private`).

## Main declarations
- Regret & FTRL: `onlineRegret`, `linearizedRegret`, `innerLinearizedRegret`,
  `convexOn_sub_le_fderiv_sub`, `onlineRegret_le_linearizedRegret`,
  `onlineRegret_le_innerLinearizedRegret`, `beTheLeader_zeroPlus_lemma`, `ftrlObjective`,
  `IsFTRLSequence`, `ftrlIterate`, `isFTRLSequence_ftrlIterate`,
  `ftrl_stronglyConvex_regret_bound`, `ftrl_convex_regret_bound`.
- Entropy, Pinsker & Hedge: `l1Norm`, `negEntropy`, `hoeffding_mgf_bound`,
  `pinsker_finite_simplex`, `strongConvexOn_l1_negEntropy`, `hedgeWeights`, `hedgeDist`,
  `hedgeDist_mem_stdSimplex_weights`, `hedgeRegret`, `hedgeDist_eq_hedgeWeight`,
  `hedgeRegret_eq_cumLearnerLoss_sub`, `sup_hedgeRegret_eq_externalRegret`,
  `hedge_multiplicativeWeights_regret_le`, `hedge_multiplicativeWeights_regret_sqrtLogK`.
- OGD & Online-to-Batch: `norm_metricProj_sub_sq_add_le`, `norm_metricProj_sub_sq_le`,
  `norm_submodule_orthogonalProjection_sub_sq_le`, `ogdStep`, `ogdIterate`,
  `onlineGradientDescent_constStep_regret`, `onlineGradientDescent_zinkevich_regret`,
  `strongConvexOn_sub_le_inner_sub`, `onlineGradientDescent_stronglyConvex_regret`,
  `averagedIterate`, `onlineToBatch_convex_excessRisk`, `pastSampleFiltration`,
  `pastSampleFiltration_def`, `onlineToBatch_expected_excessRisk`.

## Formalization notes
None.
-/

public section

namespace PaperLib.Optimization.Online.Regret

open Filter Finset MeasureTheory ProbabilityTheory
open PaperLib.Optimization.FirstOrder
open scoped Topology InnerProductSpace

/-! ### 1. Online Convex Optimization & Regret API -/

section RegretAPI

variable {E : Type*}

/-- Cumulative static regret of an online decision sequence `x : ℕ → E` against a fixed
comparator `u : E` over `T` rounds with loss sequence `ℓ : ℕ → E → ℝ`. -/
@[expose] def onlineRegret (ℓ : ℕ → E → ℝ) (x : ℕ → E) (T : ℕ) (u : E) : ℝ :=
  ∑ t ∈ Finset.range T, (ℓ t (x t) - ℓ t u)

/-- Definitional unfolding of `onlineRegret`. -/
theorem onlineRegret_def (ℓ : ℕ → E → ℝ) (x : ℕ → E) (T : ℕ) (u : E) :
    onlineRegret ℓ x T u = ∑ t ∈ Finset.range T, (ℓ t (x t) - ℓ t u) := rfl

/-- Zero-horizon online regret vanishes identically. -/
@[simp] theorem onlineRegret_zero (ℓ : ℕ → E → ℝ) (x : ℕ → E) (u : E) :
    onlineRegret ℓ x 0 u = 0 := by simp [onlineRegret_def]

/-- One-step recurrence for `onlineRegret`. -/
@[simp] theorem onlineRegret_succ (ℓ : ℕ → E → ℝ) (x : ℕ → E) (T : ℕ) (u : E) :
    onlineRegret ℓ x (T + 1) u = onlineRegret ℓ x T u + (ℓ T (x T) - ℓ T u) := by
  simp only [onlineRegret_def, Finset.sum_range_succ]

/-- Adding a decision-independent baseline `c t` leaves `onlineRegret` invariant. -/
@[simp] theorem onlineRegret_add_const (ℓ : ℕ → E → ℝ) (c : ℕ → ℝ) (x : ℕ → E) (T : ℕ) (u : E) :
    onlineRegret (fun t z ↦ ℓ t z + c t) x T u = onlineRegret ℓ x T u :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Cumulative linearized regret against `u : E` for dual functionals `g : ℕ → StrongDual ℝ E`. -/
@[expose] def linearizedRegret [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℕ → StrongDual ℝ E) (x : ℕ → E) (T : ℕ) (u : E) : ℝ := ∑ t ∈ Finset.range T, g t (x t - u)

/-- Definitional unfolding of `linearizedRegret`. -/
theorem linearizedRegret_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℕ → StrongDual ℝ E) (x : ℕ → E) (T : ℕ) (u : E) :
    linearizedRegret g x T u = ∑ t ∈ Finset.range T, g t (x t - u) := rfl

/-- Zero-horizon linearized regret vanishes identically. -/
@[simp] theorem linearizedRegret_zero [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℕ → StrongDual ℝ E) (x : ℕ → E) (u : E) :
    linearizedRegret g x 0 u = 0 := by simp [linearizedRegret_def]

/-- One-step recurrence for `linearizedRegret`. -/
@[simp] theorem linearizedRegret_succ [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℕ → StrongDual ℝ E) (x : ℕ → E) (T : ℕ) (u : E) :
    linearizedRegret g x (T + 1) u = linearizedRegret g x T u + g T (x T - u) := by
  simp only [linearizedRegret_def, Finset.sum_range_succ]

/-- Linearized regret equals `onlineRegret` for the linear loss sequence `z ↦ g t z`. -/
theorem linearizedRegret_eq_onlineRegret [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℕ → StrongDual ℝ E) (x : ℕ → E) (T : ℕ) (u : E) :
    linearizedRegret g x T u = onlineRegret (fun t z ↦ g t z) x T u :=
  Finset.sum_congr rfl fun t _ ↦ map_sub (g t) (x t) u

/-- Inner-product specialization of `linearizedRegret` in a real inner product space `H`. -/
@[expose] noncomputable def innerLinearizedRegret {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (g : ℕ → H) (x : ℕ → H) (T : ℕ) (u : H) : ℝ :=
  linearizedRegret (fun t ↦ innerSL ℝ (g t)) x T u

/-- Definitional unfolding of `innerLinearizedRegret`. -/
theorem innerLinearizedRegret_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : ℕ → H) (x : ℕ → H) (T : ℕ) (u : H) :
    innerLinearizedRegret g x T u = linearizedRegret (fun t ↦ innerSL ℝ (g t)) x T u := rfl

/-- Explicit inner-product sum formula for `innerLinearizedRegret`. -/
@[simp] theorem innerLinearizedRegret_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (g : ℕ → H) (x : ℕ → H) (T : ℕ) (u : H) :
    innerLinearizedRegret g x T u = ∑ t ∈ Finset.range T, ⟪g t, x t - u⟫_ℝ := by
  simp [innerLinearizedRegret_def, linearizedRegret_def, innerSL_apply_apply]

/-- Zero-horizon inner linearized regret vanishes identically. -/
theorem innerLinearizedRegret_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : ℕ → H) (x : ℕ → H) (u : H) : innerLinearizedRegret g x 0 u = 0 := by simp

/-- One-step recurrence for `innerLinearizedRegret`. -/
theorem innerLinearizedRegret_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : ℕ → H) (x : ℕ → H) (T : ℕ) (u : H) :
    innerLinearizedRegret g x (T + 1) u = innerLinearizedRegret g x T u + ⟪g T, x T - u⟫_ℝ := by
  simp [Finset.sum_range_succ]

private theorem strongConvexOn_sub_le_fderiv_sub [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {μ : ℝ} {f : E → ℝ} {g : StrongDual ℝ E} {x u : E}
    (hf : StrongConvexOn K μ f) (hx : x ∈ K) (hu : u ∈ K) (hd : HasFDerivAt f g x) :
    f x - f u ≤ g (x - u) - (μ / 2) * ‖x - u‖ ^ 2 := by
  have hd_line : HasDerivAt (fun t : ℝ ↦ f (x + t • (u - x))) (g (u - x)) 0 :=
    (by simpa using hd : HasFDerivAt f g (x + (0 : ℝ) • (u - x))).comp_hasDerivAt (0 : ℝ)
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (u - x)).const_add x)
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x +
    t • (u - x)) - f x)) (𝓝[>] (0 : ℝ)) (𝓝 (g (u - x))) := by
    simpa [smul_eq_mul] using hd_line.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ * (f (x + t • (u - x)) - f x) ≤ f u - f x - (1 - t) * (μ / 2 * ‖x - u‖ ^ 2) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb : x + t • (u - x) = (1 - t) • x + t • u := by rw [smul_sub, sub_smul, one_smul]; abel
    have hsc := hf.2 hx hu (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hsc
    exact (mul_le_mul_of_nonneg_left (by linarith :
      f (x + t • (u - x)) - f x ≤ t * (f u - f x - (1 - t) * (μ / 2 * ‖x - u‖ ^ 2)))
      (inv_nonneg.mpr ht.1.le)).trans_eq (by rw [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul])
  have hlim_rhs : Tendsto (fun t : ℝ ↦ f u - f x - (1 - t) * (μ / 2 * ‖x - u‖ ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (f u - f x - (μ / 2) * ‖x - u‖ ^ 2)) := by
    simpa using ((tendsto_const_nhds.sub
      ((tendsto_const_nhds.sub tendsto_id).mul tendsto_const_nhds)) :
      Tendsto (fun t : ℝ ↦ f u - f x - (1 - t) * (μ / 2 * ‖x - u‖ ^ 2)) (𝓝 (0 : ℝ))
        (𝓝 (f u - f x - (1 - 0) * (μ / 2 * ‖x - u‖ ^ 2)))).mono_left nhdsWithin_le_nhds
  linarith [le_of_tendsto_of_tendsto hlim hlim_rhs hev,
    show g (x - u) = -g (u - x) by rw [← neg_sub u x, map_neg]]

/-- Supporting-hyperplane inequality for a convex function on `K` at a Fréchet-differentiable
point `x ∈ K`. -/
theorem convexOn_sub_le_fderiv_sub [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {f : E → ℝ} {g : StrongDual ℝ E} {x u : E}
    (hf : ConvexOn ℝ K f) (hx : x ∈ K) (hu : u ∈ K) (hd : HasFDerivAt f g x) :
    f x - f u ≤ g (x - u) := by
  simpa using strongConvexOn_sub_le_fderiv_sub (μ := 0)
    ⟨hf.1, fun _ ha _ hb _ _ hs ht hst ↦ by simpa using hf.2 ha hb hs ht hst⟩ hx hu hd

/-- Convexity upper bound on `onlineRegret` via dual subgradients. -/
theorem onlineRegret_le_linearizedRegret_of_subgradient [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℓ : ℕ → E → ℝ} {g : ℕ → StrongDual ℝ E} {x : ℕ → E} {T : ℕ} {u : E}
    (hsub : ∀ t < T, ℓ t (x t) - ℓ t u ≤ g t (x t - u)) :
    onlineRegret ℓ x T u ≤ linearizedRegret g x T u :=
  Finset.sum_le_sum fun t ht ↦ hsub t (Finset.mem_range.mp ht)

/-- Convexity upper bound on `onlineRegret` by `linearizedRegret` for Fréchet-differentiable
convex losses `ℓ t`. -/
theorem onlineRegret_le_linearizedRegret [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {ℓ : ℕ → E → ℝ} {g : ℕ → StrongDual ℝ E} {x : ℕ → E} {T : ℕ} {u : E}
    (hx : ∀ t < T, x t ∈ K) (hu : u ∈ K) (hconv : ∀ t < T, ConvexOn ℝ K (ℓ t))
    (hderiv : ∀ t < T, HasFDerivAt (ℓ t) (g t) (x t)) :
    onlineRegret ℓ x T u ≤ linearizedRegret g x T u :=
  onlineRegret_le_linearizedRegret_of_subgradient fun t ht ↦
    convexOn_sub_le_fderiv_sub (hconv t ht) (hx t ht) hu (hderiv t ht)

/-- Inner-product specialization of `onlineRegret_le_linearizedRegret` in a complete real
inner product space `H` using `HasGradientAt`. -/
theorem onlineRegret_le_innerLinearizedRegret {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set H} {ℓ : ℕ → H → ℝ} {g : ℕ → H}
    {x : ℕ → H} {T : ℕ} {u : H} (hx : ∀ t < T, x t ∈ K) (hu : u ∈ K)
    (hconv : ∀ t < T, ConvexOn ℝ K (ℓ t)) (hgrad : ∀ t < T, HasGradientAt (ℓ t) (g t) (x t)) :
    onlineRegret ℓ x T u ≤ innerLinearizedRegret g x T u :=
  onlineRegret_le_linearizedRegret hx hu hconv fun t ht ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgrad t ht)

end RegretAPI

/-! ### 2. Be-The-Leader (BTL) Telescoping Induction Lemma -/

section BeTheLeader

variable {E : Type*}

/-- **Be-The-Leader (BTL) telescoping induction lemma** with initial regularizer `f₀`:
if `x 0` minimizes `f₀` on `K` and each `x (t + 1)` minimizes `f₀ z + ∑ s < t + 1, f s z` on `K`,
then `∑ t < T, f t (x (t + 1)) ≤ f₀ u - f₀ (x 0) + ∑ t < T, f t u` for every `u ∈ K`. -/
theorem beTheLeader_zeroPlus_lemma {K : Set E} {f₀ : E → ℝ} {f : ℕ → E → ℝ}
    {x : ℕ → E} {T : ℕ} (hx : ∀ t ≤ T, x t ∈ K) (hx0 : IsMinOn f₀ K (x 0))
    (hmin : ∀ t < T, IsMinOn (fun z ↦ f₀ z + ∑ s ∈ Finset.range (t + 1), f s z) K (x (t + 1))) :
    ∀ u ∈ K, ∑ t ∈ Finset.range T, f t (x (t + 1)) ≤
      f₀ u - f₀ (x 0) + ∑ t ∈ Finset.range T, f t u := by
  induction T with
  | zero =>
    intro u hu; simp only [Finset.range_zero, Finset.sum_empty]
    have h0 : f₀ (x 0) ≤ f₀ u := hx0 hu; linarith
  | succ T ih =>
    intro u hu
    have h_ih := ih (fun t ht ↦ hx t (Nat.le_succ_of_le ht))
      (fun t ht ↦ hmin t (Nat.lt_succ_of_lt ht)) (x (T + 1)) (hx (T + 1) le_rfl)
    have h_last : f₀ (x (T + 1)) + ∑ s ∈ Finset.range (T + 1), f s (x (T + 1)) ≤
        f₀ u + ∑ s ∈ Finset.range (T + 1), f s u := hmin T (Nat.lt_succ_self T) hu
    rw [Finset.sum_range_succ] at h_last ⊢; linarith

end BeTheLeader

/-! ### 3. General FTRL Stability-Plus-Penalty Regret Bound -/

section FTRL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Round-`t` Follow-The-Regularized-Leader objective `z ↦ η⁻¹ * ψ z + ∑ s < t, g s z`. -/
@[expose] noncomputable def ftrlObjective (ψ : E → ℝ) (η : ℝ) (g : ℕ → StrongDual ℝ E)
    (t : ℕ) (z : E) : ℝ := η⁻¹ * ψ z + ∑ s ∈ Finset.range t, g s z

/-- Definitional unfolding of `ftrlObjective`. -/
theorem ftrlObjective_def (ψ : E → ℝ) (η : ℝ) (g : ℕ → StrongDual ℝ E) (t : ℕ) :
    ftrlObjective ψ η g t = fun z ↦ η⁻¹ * ψ z + ∑ s ∈ Finset.range t, g s z := rfl

/-- Fully-applied formula for `ftrlObjective`. -/
@[simp] theorem ftrlObjective_apply (ψ : E → ℝ) (η : ℝ) (g : ℕ → StrongDual ℝ E) (t : ℕ) (z : E) :
    ftrlObjective ψ η g t z = η⁻¹ * ψ z + ∑ s ∈ Finset.range t, g s z := rfl

/-- At round `0`, `ftrlObjective` reduces to `η⁻¹ * ψ z`. -/
theorem ftrlObjective_zero (ψ : E → ℝ) (η : ℝ) (g : ℕ → StrongDual ℝ E) (z : E) :
    ftrlObjective ψ η g 0 z = η⁻¹ * ψ z := by simp

/-- One-step update of `ftrlObjective`. -/
theorem ftrlObjective_succ (ψ : E → ℝ) (η : ℝ) (g : ℕ → StrongDual ℝ E) (t : ℕ) (z : E) :
    ftrlObjective ψ η g (t + 1) z = ftrlObjective ψ η g t z + g t z := by
  simp [Finset.sum_range_succ, add_assoc]

/-- Predicate asserting that `x : ℕ → E` is an FTRL iterate sequence on `K` for regularizer `ψ`,
learning rate `η`, and linear loss functionals `g`. -/
@[expose] def IsFTRLSequence (K : Set E) (ψ : E → ℝ) (η : ℝ) (g : ℕ → StrongDual ℝ E)
    (x : ℕ → E) : Prop := ∀ t : ℕ, x t ∈ K ∧ IsMinOn (ftrlObjective ψ η g t) K (x t)

/-- Definitional unfolding of `IsFTRLSequence`. -/
theorem isFTRLSequence_def (K : Set E) (ψ : E → ℝ) (η : ℝ) (g : ℕ → StrongDual ℝ E) (x : ℕ → E) :
    IsFTRLSequence K ψ η g x = ∀ t : ℕ, x t ∈ K ∧ IsMinOn (ftrlObjective ψ η g t) K (x t) := rfl

/-- Canonical FTRL iterate selector returning a minimizer of `ftrlObjective ψ η g t` on `K`
when one exists (and fallback `x₀` otherwise). -/
@[expose] noncomputable def ftrlIterate (K : Set E) (ψ : E → ℝ) (η : ℝ)
    (g : ℕ → StrongDual ℝ E) (x₀ : E) (t : ℕ) : E :=
  @dite E (∃ z ∈ K, IsMinOn (ftrlObjective ψ η g t) K z) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ x₀)

/-- Definitional unfolding of `ftrlIterate`. -/
theorem ftrlIterate_def (K : Set E) (ψ : E → ℝ) (η : ℝ) (g : ℕ → StrongDual ℝ E) (x₀ : E) (t : ℕ) :
    ftrlIterate K ψ η g x₀ t =
      @dite E (∃ z ∈ K, IsMinOn (ftrlObjective ψ η g t) K z) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ x₀) := rfl

/-- When `ftrlObjective ψ η g t` attains its minimum on `K` at every round `t`, `ftrlIterate`
satisfies `IsFTRLSequence`. -/
theorem isFTRLSequence_ftrlIterate {K : Set E} {ψ : E → ℝ} {η : ℝ} {g : ℕ → StrongDual ℝ E}
    (x₀ : E) (hex : ∀ t : ℕ, ∃ z ∈ K, IsMinOn (ftrlObjective ψ η g t) K z) :
    IsFTRLSequence K ψ η g (ftrlIterate K ψ η g x₀) := fun t ↦ by
  have ht := hex t; rw [ftrlIterate_def, dite_eq_left ht]; exact ht.choose_spec

private theorem strongConvexOn_isMinOn_quadratic_growth {K : Set E} {m : ℝ} {F : E → ℝ}
    (hF : StrongConvexOn K m F) {xStar y : E}
    (hx : xStar ∈ K) (hmin : IsMinOn F K xStar) (hy : y ∈ K) :
    F xStar + m / 2 * ‖xStar - y‖ ^ 2 ≤ F y := by
  have hlim : Tendsto (fun θ : ℝ ↦ (1 - θ) * (m / 2 * ‖xStar - y‖ ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (m / 2 * ‖xStar - y‖ ^ 2)) := by
    simpa using (((tendsto_const_nhds.sub tendsto_id).mul tendsto_const_nhds) :
      Tendsto (fun θ : ℝ ↦ (1 - θ) * (m / 2 * ‖xStar - y‖ ^ 2)) (𝓝 (0 : ℝ))
        (𝓝 ((1 - 0) * (m / 2 * ‖xStar - y‖ ^ 2)))).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ θ : ℝ in 𝓝[>] (0 : ℝ), (1 - θ) * (m / 2 * ‖xStar - y‖ ^ 2) ≤ F y - F xStar := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ
    have hle : F xStar ≤ F ((1 - θ) • xStar + θ • y) :=
      hmin (hF.1 hx hy (sub_nonneg.mpr hθ.2.le) hθ.1.le (sub_add_cancel 1 θ))
    have hsc := hF.2 hx hy (sub_nonneg.mpr hθ.2.le) hθ.1.le (sub_add_cancel 1 θ)
    simp only [smul_eq_mul] at hsc
    exact le_of_mul_le_mul_left (by linarith :
      θ * ((1 - θ) * (m / 2 * ‖xStar - y‖ ^ 2)) ≤ θ * (F y - F xStar)) hθ.1
  linarith [le_of_tendsto hlim hev]

private theorem strongConvexOn_ftrlObjective {K : Set E} {ψ : E → ℝ} {η : ℝ}
    (g : ℕ → StrongDual ℝ E) (t : ℕ) (hψ : StrongConvexOn K 1 ψ) (hη : 0 < η) :
    StrongConvexOn K η⁻¹ (ftrlObjective ψ η g t) := ⟨hψ.1, fun x hx y hy a b ha hb hab ↦ by
  have h1 := hψ.2 hx hy ha hb hab
  simp only [ftrlObjective_apply, smul_eq_mul] at h1 ⊢
  rw [show (∑ s ∈ Finset.range t, g s (a • x + b • y)) =
      a * (∑ s ∈ Finset.range t, g s x) + b * (∑ s ∈ Finset.range t, g s y) by
    simp only [map_add, map_smul, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]]
  linarith [mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hη.le)]⟩

private theorem ftrl_one_step_stability {K : Set E} {ψ : E → ℝ} {η : ℝ}
    {g : ℕ → StrongDual ℝ E} {x : ℕ → E}
    (hψ : StrongConvexOn K 1 ψ) (hη : 0 < η) (hx : IsFTRLSequence K ψ η g x) (t : ℕ) :
    ftrlObjective ψ η g t (x t) + g t (x t) ≤
      ftrlObjective ψ η g (t + 1) (x (t + 1)) + (η / 2) * ‖g t‖ ^ 2 := by
  have hgrowth := strongConvexOn_isMinOn_quadratic_growth
    (strongConvexOn_ftrlObjective g t hψ hη) (hx t).1 (hx t).2 (hx (t + 1)).1
  have hdual : g t (x t) - g t (x (t + 1)) ≤ ‖g t‖ * ‖x t - x (t + 1)‖ := by
    rw [← map_sub]
    exact (le_abs_self _).trans (by
      simpa [Real.norm_eq_abs] using (g t).le_opNorm (x t - x (t + 1)))
  have hyoung : ‖g t‖ * ‖x t - x (t + 1)‖ ≤
      (η / 2) * ‖g t‖ ^ 2 + η⁻¹ / 2 * ‖x t - x (t + 1)‖ ^ 2 := by
    have hmul : 0 ≤ η⁻¹ * (η * ‖g t‖ - ‖x t - x (t + 1)‖) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hη.le) (sq_nonneg _)
    linarith [show η⁻¹ * (η * ‖g t‖ - ‖x t - x (t + 1)‖) ^ 2 =
      2 * ((η / 2) * ‖g t‖ ^ 2 + η⁻¹ / 2 * ‖x t - x (t + 1)‖ ^ 2 - ‖g t‖ * ‖x t - x (t + 1)‖) by
        field_simp [hη.ne']; ring]
  rw [ftrlObjective_succ]; linarith

/-- **General FTRL stability-plus-penalty regret bound**: on a convex set `K`, if `ψ` is
`1`-strongly convex on `K`, `η > 0`, and `x` is an FTRL sequence for `g : ℕ → StrongDual ℝ E`,
then `linearizedRegret g x T u ≤
  (ψ u - ψ (x 0)) / η + (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2`. -/
theorem ftrl_stronglyConvex_regret_bound {K : Set E} {ψ : E → ℝ} {η : ℝ}
    {g : ℕ → StrongDual ℝ E} {x : ℕ → E} {T : ℕ} {u : E}
    (hψ : StrongConvexOn K 1 ψ) (hη : 0 < η) (hx : IsFTRLSequence K ψ η g x) (hu : u ∈ K) :
    linearizedRegret g x T u ≤ (ψ u - ψ (x 0)) / η + (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 := by
  have htel : ftrlObjective ψ η g 0 (x 0) + ∑ t ∈ Finset.range T, g t (x t) ≤
      ftrlObjective ψ η g T (x T) + (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 := by
    induction T with
    | zero => simp
    | succ T ih =>
      have hstep := ftrl_one_step_stability hψ hη hx T
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]; linarith
  have hminT : ftrlObjective ψ η g T (x T) ≤ ftrlObjective ψ η g T u := (hx T).2 hu
  have hreg : linearizedRegret g x T u =
      (∑ t ∈ Finset.range T, g t (x t)) - ∑ t ∈ Finset.range T, g t u := by
    simp only [linearizedRegret_def, map_sub, Finset.sum_sub_distrib]
  linarith [ftrlObjective_zero ψ η g (x 0), ftrlObjective_apply ψ η g T u,
    show η⁻¹ * ψ u - η⁻¹ * ψ (x 0) = (ψ u - ψ (x 0)) / η by rw [div_eq_inv_mul]; ring]

/-- Convex loss corollary of `ftrl_stronglyConvex_regret_bound`: when `ℓ t` is convex on `K`
with Fréchet derivative `g t` at `x t`, FTRL enjoys the same regret bound for `onlineRegret`. -/
theorem ftrl_convex_regret_bound {K : Set E} {ψ : E → ℝ} {η : ℝ}
    {ℓ : ℕ → E → ℝ} {g : ℕ → StrongDual ℝ E} {x : ℕ → E} {T : ℕ} {u : E}
    (hψ : StrongConvexOn K 1 ψ) (hη : 0 < η) (hx : IsFTRLSequence K ψ η g x) (hu : u ∈ K)
    (hconv : ∀ t < T, ConvexOn ℝ K (ℓ t)) (hderiv : ∀ t < T, HasFDerivAt (ℓ t) (g t) (x t)) :
    onlineRegret ℓ x T u ≤ (ψ u - ψ (x 0)) / η + (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 :=
  (onlineRegret_le_linearizedRegret (fun t _ ↦ (hx t).1) hu hconv hderiv).trans
    (ftrl_stronglyConvex_regret_bound hψ hη hx hu)

end FTRL

/-! ### 4. Negative-Entropy FTRL, Pinsker on the Simplex & Hedge / Multiplicative Weights -/

section HedgeAndEntropy

variable {ι : Type*}

section EntropyAux

variable [Fintype ι]

/-- Finite `ℓ₁`-norm `∑ i, |v i|` on `ι → ℝ`. -/
@[expose] def l1Norm (v : ι → ℝ) : ℝ := ∑ i, |v i|

/-- Definitional unfolding of `l1Norm`. -/
theorem l1Norm_def (v : ι → ℝ) : l1Norm v = ∑ i, |v i| := rfl

/-- Nonnegativity of `l1Norm`. -/
theorem l1Norm_nonneg (v : ι → ℝ) : 0 ≤ l1Norm v := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Absolute homogeneity of `l1Norm`. -/
theorem l1Norm_smul (c : ℝ) (v : ι → ℝ) : l1Norm (c • v) = |c| * l1Norm v := by
  simp only [l1Norm_def, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

/-- Negation invariance of `l1Norm`. -/
theorem l1Norm_neg (v : ι → ℝ) : l1Norm (-v) = l1Norm v := by simp [l1Norm_def]

/-- Negative Shannon entropy `∑ i, p i * Real.log (p i)` on `ι → ℝ`. -/
@[expose] noncomputable def negEntropy (p : ι → ℝ) : ℝ := ∑ i, p i * Real.log (p i)

/-- Definitional unfolding of `negEntropy`. -/
theorem negEntropy_def (p : ι → ℝ) : negEntropy p = ∑ i, p i * Real.log (p i) := rfl

private theorem log_bernoulli_mgf_le {q u : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Real.log (1 - q + q * Real.exp u) ≤ q * u + u ^ 2 / 8 := by
  have hpos : ∀ z : ℝ, 0 < 1 - q + q * Real.exp z := fun z ↦ by
    rcases hq0.eq_or_lt with rfl | hq_pos
    · norm_num
    · linarith [mul_pos hq_pos (Real.exp_pos z), sub_nonneg.mpr hq1]
  let g : ℝ → ℝ := fun z ↦ Real.log (1 - q + q * Real.exp z) - q * z
  let g' : ℝ → ℝ := fun z ↦ q * Real.exp z / (1 - q + q * Real.exp z) - q
  let g'' : ℝ → ℝ := fun z ↦ q * Real.exp z * (1 - q) / (1 - q + q * Real.exp z) ^ 2
  have hg : ∀ z : ℝ, HasDerivAt g (g' z) z := fun z ↦
    ((by simpa using ((Real.hasDerivAt_exp z).const_mul q).const_add (1 - q) :
      HasDerivAt (fun w ↦ 1 - q + q * Real.exp w) (q * Real.exp z) z).log (hpos z).ne').sub
      (by simpa using (hasDerivAt_id z).const_mul q)
  have hg' : ∀ z : ℝ, HasDerivAt g' (g'' z) z := fun z ↦ by
    have hnum : HasDerivAt (fun w ↦ q * Real.exp w) (q * Real.exp z) z := by
      simpa using (Real.hasDerivAt_exp z).const_mul q
    have hden : HasDerivAt (fun w ↦ 1 - q + q * Real.exp w) (q * Real.exp z) z := by
      simpa using hnum.const_add (1 - q)
    have hquot := (hnum.div hden (hpos z).ne').sub_const q
    have hd : (q * Real.exp z * (1 - q + q * Real.exp z) - q * Real.exp z * (q * Real.exp z)) /
        (1 - q + q * Real.exp z) ^ 2 = g'' z := by
      dsimp only [g'']; field_simp [(hpos z).ne']; ring
    rwa [hd] at hquot
  have hsec : ∀ z : ℝ, g'' z ≤ 1 / 4 := fun z ↦ by
    rw [div_le_div_iff₀ (sq_pos_of_ne_zero (hpos z).ne') (by norm_num : (0 : ℝ) < 4)]
    linarith [sq_nonneg (1 - q - q * Real.exp z)]
  have hcomp := TauCeti.sub_sub_deriv_le_of_second_deriv_le
    (g := fun s ↦ g (s * u)) (g' := fun s ↦ u * g' (s * u)) (g'' := fun s ↦ u ^ 2 * g'' (s * u))
    (C := u ^ 2 / 4)
    (fun s _ ↦ by
      have hc := (hg (s * u)).comp s (by simpa using (hasDerivAt_id s).mul_const u)
      rw [mul_comm] at hc; exact hc.hasDerivWithinAt)
    (fun s _ ↦ by
      have hc := ((hg' (s * u)).comp s (by simpa using (hasDerivAt_id s).mul_const u)).const_mul u
      rw [show u * (g'' (s * u) * u) = u ^ 2 * g'' (s * u) by ring] at hc
      exact hc.hasDerivWithinAt)
    (fun s _ ↦ (mul_le_mul_of_nonneg_left (hsec (s * u)) (sq_nonneg u)).trans_eq (by ring))
  simp only [zero_mul, one_mul, show g 0 = 0 by simp [g], show g' 0 = 0 by simp [g'], mul_zero]
    at hcomp
  dsimp only [g] at hcomp; linarith

/-- **Hoeffding's MGF bound** on the finite probability simplex
`Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ))`: for any simplex point
`p`, bounded random variable `X i ∈ [a, b]`, and any `η : ℝ`,
`Real.log (∑ i, p i * Real.exp (-η * X i)) ≤ -η * (∑ i, p i * X i) + η ^ 2 * (b - a) ^ 2 / 8`. -/
theorem hoeffding_mgf_bound {p X : ι → ℝ} {a b : ℝ}
    (hp : p ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ)))
    (hX : ∀ i, X i ∈ Set.Icc a b) (η : ℝ) :
    Real.log (∑ i, p i * Real.exp (-η * X i)) ≤
      -η * (∑ i, p i * X i) + η ^ 2 * (b - a) ^ 2 / 8 := by
  rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff] at hp
  have hab : a ≤ b := by
    have hne : Nonempty ι := by
      by_contra hempty; have : IsEmpty ι := not_nonempty_iff.mp hempty
      have h0 := hp.2; simp at h0
    obtain ⟨i₀⟩ := hne; exact (hX i₀).1.trans (hX i₀).2
  rcases hab.eq_or_lt with rfl | hab_lt
  · have hX_eq : ∀ i, X i = a := fun i ↦ le_antisymm (hX i).2 (hX i).1
    simp only [hX_eq, ← Finset.sum_mul, hp.2, one_mul, Real.log_exp]; ring_nf; exact le_rfl
  · set h : ℝ := b - a; have hh_pos : 0 < h := sub_pos.mpr hab_lt
    set t : ℝ := -η; set Y : ι → ℝ := fun i ↦ X i - a; set q : ℝ := (∑ i, p i * Y i) / h
    have hY : ∀ i, Y i ∈ Set.Icc 0 h :=
      fun i ↦ ⟨sub_nonneg.mpr (hX i).1, sub_le_sub_right (hX i).2 a⟩
    have hq0 : 0 ≤ q :=
      div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp.1 i) (hY i).1) hh_pos.le
    have hq1 : q ≤ 1 := (div_le_one hh_pos).mpr <|
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hY i).2 (hp.1 i)).trans_eq
        (by simp [← Finset.sum_mul, hp.2])
    have hconv_exp : ∀ i, Real.exp (t * Y i) ≤ (1 - Y i / h) + (Y i / h) * Real.exp (t * h) := by
      intro i
      have hcomb : (1 - Y i / h) * (t * 0) + (Y i / h) * (t * h) = t * Y i := by
        field_simp [hh_pos.ne']; ring
      have hc := convexOn_exp.2 (Set.mem_univ (t * 0)) (Set.mem_univ (t * h))
        (sub_nonneg.mpr ((div_le_one hh_pos).mpr (hY i).2)) (div_nonneg (hY i).1 hh_pos.le)
        (sub_add_cancel 1 (Y i / h))
      rwa [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcomb, mul_zero,
        Real.exp_zero, mul_one] at hc
    have hsum_le : ∑ i, p i * Real.exp (t * Y i) ≤ 1 - q + q * Real.exp (t * h) := by
      calc ∑ i, p i * Real.exp (t * Y i)
          ≤ ∑ i, p i * ((1 - Y i / h) + (Y i / h) * Real.exp (t * h)) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hconv_exp i) (hp.1 i)
        _ = ∑ i, (p i - (p i * Y i) / h + (p i * Y i) / h * Real.exp (t * h)) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 1 - q + q * Real.exp (t * h) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
              ← Finset.sum_mul, hp.2, q]
    have hsum_pos : 0 < ∑ i, p i * Real.exp (t * Y i) := by
      by_contra hle; push Not at hle
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
        mul_nonneg (hp.1 i) (Real.exp_pos _).le)).mp
        (le_antisymm hle (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp.1 i) (Real.exp_pos _).le))
      have hp0 : ∀ i, p i = 0 := fun i ↦
        (mul_eq_zero.mp (hzero i (Finset.mem_univ i))).resolve_right (Real.exp_pos _).ne'
      have h1 := hp.2; simp [hp0] at h1
    have hlog := (Real.log_le_log hsum_pos hsum_le).trans (log_bernoulli_mgf_le hq0 hq1)
    have hshift_lhs : ∑ i, p i * Real.exp (t * X i) =
        Real.exp (t * a) * ∑ i, p i * Real.exp (t * Y i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [show Real.exp (t * X i) = Real.exp (t * a) * Real.exp (t * Y i) by
          rw [← Real.exp_add]; congr 1; dsimp only [Y]; ring]; ring
    have hshift_rhs : t * (∑ i, p i * X i) = t * a + q * (t * h) := by
      have hq_mul : q * h = ∑ i, p i * Y i := div_mul_cancel₀ _ hh_pos.ne'
      have hsumY : ∑ i, p i * Y i = (∑ i, p i * X i) - a := by
        simp only [Y, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul]
      calc t * (∑ i, p i * X i) = t * a + t * ((∑ i, p i * X i) - a) := by ring
        _ = t * a + t * (q * h) := by rw [← hsumY, ← hq_mul]
        _ = t * a + q * (t * h) := by ring
    rw [hshift_lhs, Real.log_mul (Real.exp_pos _).ne' hsum_pos.ne', Real.log_exp]
    linarith [show (t * h) ^ 2 / 8 = η ^ 2 * (b - a) ^ 2 / 8 by dsimp only [t, h]; ring]

/-- **Pinsker's inequality on finite probability distributions**: for `p, q` in the standard
simplex with `∀ i, q i = 0 → p i = 0`,
`(1 / 2) * (l1Norm (p - q)) ^ 2 ≤ InformationTheory.discreteKLDiv p q`. -/
theorem pinsker_finite_simplex {p q : ι → ℝ}
    (hp : p ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ)))
    (hq : q ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ)))
    (habs : ∀ i, q i = 0 → p i = 0) :
    (1 / 2 : ℝ) * (l1Norm (p - q)) ^ 2 ≤ InformationTheory.discreteKLDiv p q := by
  classical
  rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff] at hp hq
  let S := {i : ι // 0 < q i}; let _ : MeasurableSpace S := ⊤
  have : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have hzr : ∀ i, ¬ 0 < q i → q i = 0 := fun i hn ↦ le_antisymm (not_lt.mp hn) (hq.1 i)
  have hzp : ∀ i, ¬ 0 < q i → p i = 0 := fun i hn ↦ habs i (hzr i hn)
  have hrest : ∀ (f : ι → ℝ), (∀ i, ¬ 0 < q i → f i = 0) →
      ∑ x : S, f x.1 = ∑ i : ι, f i := fun f hf0 ↦ by
    have hc : ∑ x : {i : ι // ¬ 0 < q i}, f x.1 = 0 := Finset.sum_eq_zero fun x _ ↦ hf0 x.1 x.2
    linarith [Fintype.sum_subtype_add_sum_subtype (fun i ↦ 0 < q i) f]
  have hpS : (fun x : S ↦ p x.1) ∈ Set.range (fun t : Convexity.StdSimplex ℝ S ↦ (t.weights : S →
    ℝ)) :=
    Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨fun x ↦ hp.1 x.1,
      (hrest p hzp).trans hp.2⟩
  have hqS : (fun x : S ↦ q x.1) ∈ Set.range (fun t : Convexity.StdSimplex ℝ S ↦ (t.weights : S →
    ℝ)) :=
    Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨fun x ↦ hq.1 x.1,
      (hrest q hzr).trans hq.2⟩
  rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff] at hpS hqS
  have mkPMF : ∀ {r : S → ℝ}, (∀ x, 0 ≤ r x) → ∑ x, r x = 1 → ∑ x : S, ENNReal.ofReal (r x) = 1 :=
    fun hr0 hr1 ↦ by rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hr0 x), hr1, ENNReal.ofReal_one]
  let μ : Measure S :=
    (PMF.ofFintype (fun x ↦ ENNReal.ofReal (p x.1)) (mkPMF hpS.1 hpS.2)).toMeasure
  let ν : Measure S :=
    (PMF.ofFintype (fun x ↦ ENNReal.ofReal (q x.1)) (mkPMF hqS.1 hqS.2)).toMeasure
  have hreal_μ : ∀ x : S, μ.real {x} = p x.1 := fun x ↦ by
    simp [Measure.real, μ, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      PMF.ofFintype_apply, ENNReal.toReal_ofReal (hpS.1 x)]
  have hreal_ν : ∀ x : S, ν.real {x} = q x.1 := fun x ↦ by
    simp [Measure.real, ν, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      PMF.ofFintype_apply, ENNReal.toReal_ofReal (hqS.1 x)]
  have hν_ne : ∀ x : S, ν {x} ≠ 0 := fun x h0 ↦ x.2.ne' <| by
    rw [← hreal_ν x, Measure.real, h0]; simp
  have hkl_sum : ∑ x : S, p x.1 * Real.log (p x.1 / q x.1) =
    InformationTheory.discreteKLDiv p q := by
    rw [InformationTheory.discreteKLDiv_eq_sum]
    exact hrest (fun i ↦ p i * Real.log (p i / q i)) fun i hn ↦ by simp [hzp i hn]
  have hkl_eq : InformationTheory.klDiv μ ν =
    ENNReal.ofReal (InformationTheory.discreteKLDiv p q) := by
    rw [← hkl_sum, TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_ne, probReal_univ, probReal_univ,
      add_sub_cancel_right]
    exact congrArg ENNReal.ofReal (Finset.sum_congr rfl fun x _ ↦ by rw [hreal_μ x, hreal_ν x])
  have hkl_nn : 0 ≤ InformationTheory.discreteKLDiv p q :=
    InformationTheory.discreteKLDiv_nonneg hp.1 hq.1 hp.2 hq.2 habs
  set F : Finset S := Finset.univ.filter (fun x : S ↦ q x.1 ≤ p x.1)
  let A : Set S := ⋃ x ∈ F, ({x} : Set S)
  have hpin_real : 2 * (μ.real A - ν.real A) ^ 2 ≤ InformationTheory.discreteKLDiv p q := by
    have hpin := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := μ) (ν := ν) (s := A) trivial
    rw [hkl_eq] at hpin; exact (ENNReal.ofReal_le_ofReal_iff hkl_nn).mp hpin
  have hmeas_A : ∀ (m : Measure S) [IsFiniteMeasure m] (r : S → ℝ),
      (∀ x : S, m.real {x} = r x) → m.real A = ∑ x ∈ F, r x := fun m _ r hr ↦ by
    have hU : m A = ∑ x ∈ F, m {x} :=
      measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h) (fun _ _ ↦ trivial)
    rw [measureReal_def, hU, ENNReal.toReal_sum (fun x _ ↦ measure_ne_top m {x})]
    exact Finset.sum_congr rfl fun x _ ↦ hr x
  have hl1_eq : l1Norm (p - q) = 2 * (μ.real A - ν.real A) := by
    simp only [l1Norm_def, Pi.sub_apply]
    rw [(hrest (fun i ↦ |p i - q i|) fun i hn ↦ by simp [hzp i hn, hzr i hn]).symm,
      hmeas_A μ (fun x ↦ p x.1) hreal_μ, hmeas_A ν (fun x ↦ q x.1) hreal_ν]
    have hsplit_abs := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : S ↦ q x.1 ≤ p x.1) (fun x : S ↦ |p x.1 - q x.1|)).symm
    have hsplit_sub := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : S ↦ q x.1 ≤ p x.1) (fun x : S ↦ p x.1 - q x.1)).symm
    have hsum0 : ∑ x : S, (p x.1 - q x.1) = 0 := by
      rw [Finset.sum_sub_distrib, hpS.2, hqS.2, sub_self]
    have hpos_sum : ∑ x ∈ F, |p x.1 - q x.1| = ∑ x ∈ F, (p x.1 - q x.1) :=
      Finset.sum_congr rfl fun x hx ↦ abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hx).2)
    have hneg_sum : ∑ x ∈ Finset.univ.filter (fun x : S ↦ ¬ q x.1 ≤ p x.1), |p x.1 - q x.1| =
        -(∑ x ∈ Finset.univ.filter (fun x : S ↦ ¬ q x.1 ≤ p x.1), (p x.1 - q x.1)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x hx ↦ by
        rw [abs_of_neg (sub_neg.mpr (not_le.mp (Finset.mem_filter.mp hx).2)), neg_sub]
    have hF_sub : ∑ x ∈ F, (p x.1 - q x.1) = (∑ x ∈ F, p x.1) - ∑ x ∈ F, q x.1 := by
      rw [Finset.sum_sub_distrib]
    linarith
  rw [hl1_eq] at *; linarith

end EntropyAux

/-- **`1`-strong convexity of negative entropy w.r.t. the `ℓ₁`-norm on the probability simplex**:
`TauCeti.IsStronglyConvexWrt (Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι →
  ℝ))) l1Norm 1 negEntropy`. -/
theorem strongConvexOn_l1_negEntropy (ι : Type*) [Fintype ι] :
    TauCeti.IsStronglyConvexWrt
      (Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ))) l1Norm 1 negEntropy := by
  refine ⟨Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ ι,
    fun p hp q hq a b ha hb hab ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  set r : ι → ℝ := a • p + b • q
  have hr : r ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ)) :=
    Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ ι hp hq ha hb hab
  have hp' := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hp
  have hq' := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hq
  have hr' := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hr
  have habs_p : ∀ i, r i = 0 → p i = 0 := fun i hri ↦ by
    have hap : a * p i = 0 := by
      linarith [show a * p i + b * q i = 0 from hri,
        mul_nonneg ha_pos.le (hp'.1 i), mul_nonneg hb_pos.le (hq'.1 i)]
    exact (mul_eq_zero.mp hap).resolve_left ha_pos.ne'
  have habs_q : ∀ i, r i = 0 → q i = 0 := fun i hri ↦ by
    have hbq : b * q i = 0 := by
      linarith [show a * p i + b * q i = 0 from hri,
        mul_nonneg ha_pos.le (hp'.1 i), mul_nonneg hb_pos.le (hq'.1 i)]
    exact (mul_eq_zero.mp hbq).resolve_left hb_pos.ne'
  have hlog_split : ∀ {x y : ℝ}, 0 ≤ x → 0 < y →
      x * Real.log (x / y) = x * Real.log x - x * Real.log y := fun hx hy ↦ by
    rcases hx.eq_or_lt with rfl | hx_pos
    · simp
    · rw [Real.log_div hx_pos.ne' hy.ne']; ring
  have hdecomp : a * negEntropy p + b * negEntropy q - negEntropy r =
      a * InformationTheory.discreteKLDiv p r + b * InformationTheory.discreteKLDiv q r := by
    simp only [negEntropy_def, InformationTheory.discreteKLDiv_eq_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases (hr'.1 i).eq_or_lt with hri0_symm | hri_pos
    · have hri0 : r i = 0 := hri0_symm.symm
      rw [hri0, habs_p i hri0, habs_q i hri0]; simp
    · rw [hlog_split (hp'.1 i) hri_pos, hlog_split (hq'.1 i) hri_pos,
        show r i = a * p i + b * q i from rfl]; ring
  have hpin_p := pinsker_finite_simplex hp hr habs_p
  have hpin_q := pinsker_finite_simplex hq hr habs_q
  rw [show p - r = b • (p - q) by ext i; simp [r]; linear_combination -p i * hab,
    l1Norm_smul, abs_of_pos hb_pos] at hpin_p
  rw [show q - r = (-a) • (p - q) by ext i; simp [r]; linear_combination -q i * hab,
    l1Norm_smul, abs_neg, abs_of_pos ha_pos] at hpin_q
  linarith [mul_le_mul_of_nonneg_left hpin_p ha_pos.le, mul_le_mul_of_nonneg_left hpin_q hb_pos.le,
    show a * ((1 / 2 : ℝ) * (b * l1Norm (p - q)) ^ 2) +
      b * ((1 / 2 : ℝ) * (a * l1Norm (p - q)) ^ 2) = a * b * (1 / 2 * (l1Norm (p - q)) ^ 2) by
        linear_combination (1 / 2 : ℝ) * a * b * (l1Norm (p - q)) ^ 2 * hab]

end HedgeAndEntropy

section Hedge

/-- Unnormalized Multiplicative Weights / Hedge weight vector `w t i` updated recursively by
`w (t + 1) i = w t i * Real.exp (-η * ℓ t i)`. -/
@[expose] noncomputable def hedgeWeights {ι : Type*} (w₀ : ι → ℝ) (ℓ : ℕ → ι → ℝ) (η : ℝ) :
    ℕ → ι → ℝ
  | 0 => w₀
  | t + 1 => fun i ↦ hedgeWeights w₀ ℓ η t i * Real.exp (-η * ℓ t i)

/-- Zero-round Hedge weights equal `w₀`. -/
@[simp] theorem hedgeWeights_zero {ι : Type*} (w₀ : ι → ℝ) (ℓ : ℕ → ι → ℝ) (η : ℝ) :
    hedgeWeights w₀ ℓ η 0 = w₀ := rfl

/-- One-step Multiplicative Weights update for `hedgeWeights`. -/
@[simp] theorem hedgeWeights_succ {ι : Type*} (w₀ : ι → ℝ) (ℓ : ℕ → ι → ℝ) (η : ℝ)
    (t : ℕ) (i : ι) :
    hedgeWeights w₀ ℓ η (t + 1) i = hedgeWeights w₀ ℓ η t i * Real.exp (-η * ℓ t i) := rfl

/-- Closed-form exponential cumulative-loss representation of `hedgeWeights`. -/
theorem hedgeWeights_eq_mul_exp {ι : Type*} (w₀ : ι → ℝ) (ℓ : ℕ → ι → ℝ) (η : ℝ)
    (t : ℕ) (i : ι) :
    hedgeWeights w₀ ℓ η t i = w₀ i * Real.exp (-η * ∑ s ∈ Finset.range t, ℓ s i) := by
  induction t with
  | zero => simp
  | succ t ih => rw [hedgeWeights_succ, ih, Finset.sum_range_succ, mul_add, Real.exp_add, mul_assoc]

variable {ι : Type*} [Fintype ι]

/-- Normalized Hedge probability distribution `p t i = w t i / ∑ j, w t j`. -/
@[expose] noncomputable def hedgeDist (w₀ : ι → ℝ) (ℓ : ℕ → ι → ℝ) (η : ℝ) (t : ℕ) (i : ι) : ℝ :=
  hedgeWeights w₀ ℓ η t i / ∑ j, hedgeWeights w₀ ℓ η t j

/-- Definitional unfolding of `hedgeDist`. -/
theorem hedgeDist_def (w₀ : ι → ℝ) (ℓ : ℕ → ι → ℝ) (η : ℝ) (t : ℕ) (i : ι) :
    hedgeDist w₀ ℓ η t i = hedgeWeights w₀ ℓ η t i / ∑ j, hedgeWeights w₀ ℓ η t j := rfl

/-- Positivity of the total Hedge partition function when `w₀` is nonnegative with strictly
positive total weight. -/
theorem hedgeWeights_sum_pos {w₀ : ι → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i) (hsum : 0 < ∑ i, w₀ i)
    (ℓ : ℕ → ι → ℝ) (η : ℝ) (t : ℕ) : 0 < ∑ i, hedgeWeights w₀ ℓ η t i := by
  have hnn : ∀ i, 0 ≤ hedgeWeights w₀ ℓ η t i := fun i ↦ by
    rw [hedgeWeights_eq_mul_exp]; exact mul_nonneg (hw₀ i) (Real.exp_pos _).le
  by_contra hle; push Not at hle
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hnn i)).mp
    (le_antisymm hle (Finset.sum_nonneg fun i _ ↦ hnn i))
  have hw0 : ∀ i, w₀ i = 0 := fun i ↦ by
    have hi := hzero i (Finset.mem_univ i)
    rw [hedgeWeights_eq_mul_exp] at hi; exact (mul_eq_zero.mp hi).resolve_right (Real.exp_pos _).ne'
  simp [hw0] at hsum

/-- `hedgeDist w₀ ℓ η t` lies in the standard simplex
`Set.range (fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ))` at every round `t`. -/
theorem hedgeDist_mem_stdSimplex_weights {w₀ : ι → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i)
    (hsum : 0 < ∑ i, w₀ i) (ℓ : ℕ → ι → ℝ) (η : ℝ) (t : ℕ) :
    hedgeDist w₀ ℓ η t ∈ Set.range (fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)) := by
  have hZ := hedgeWeights_sum_pos hw₀ hsum ℓ η t
  refine Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨fun i ↦ div_nonneg ?_ hZ.le, ?_⟩
  · rw [hedgeWeights_eq_mul_exp]; exact mul_nonneg (hw₀ i) (Real.exp_pos _).le
  · simp only [hedgeDist_def, ← Finset.sum_div]; exact div_self hZ.ne'

/-- Regret of a probability-distribution sequence `p : ℕ → ι → ℝ` against expert `iStar : ι`. -/
@[expose] def hedgeRegret (ℓ : ℕ → ι → ℝ) (p : ℕ → ι → ℝ) (T : ℕ) (iStar : ι) : ℝ :=
  ∑ t ∈ Finset.range T, (∑ i, p t i * ℓ t i - ℓ t iStar)

/-- Definitional unfolding of `hedgeRegret`. -/
theorem hedgeRegret_def (ℓ : ℕ → ι → ℝ) (p : ℕ → ι → ℝ) (T : ℕ) (iStar : ι) :
    hedgeRegret ℓ p T iStar = ∑ t ∈ Finset.range T, (∑ i, p t i * ℓ t i - ℓ t iStar) := rfl

/-- Zero-horizon Hedge regret vanishes identically. -/
@[simp] theorem hedgeRegret_zero (ℓ : ℕ → ι → ℝ) (p : ℕ → ι → ℝ) (iStar : ι) :
    hedgeRegret ℓ p 0 iStar = 0 := by simp [hedgeRegret_def]

/-- `hedgeRegret` coincides with `onlineRegret` for expected linear loss `q ↦ ∑ i, q i * ℓ t i`
against the point-mass comparator `Pi.single iStar 1`. -/
theorem hedgeRegret_eq_onlineRegret_single [DecidableEq ι]
    (ℓ : ℕ → ι → ℝ) (p : ℕ → ι → ℝ) (T : ℕ) (iStar : ι) :
    hedgeRegret ℓ p T iStar =
      onlineRegret (fun t q ↦ ∑ i, q i * ℓ t i) p T (Pi.single iStar 1) := by
  simp only [hedgeRegret_def, onlineRegret_def]
  exact Finset.sum_congr rfl fun t _ ↦ by simp [Pi.single_apply]

/-- Bridge between `hedgeDist` and `ProbabilityTheory.hedgeWeight`: when initialized at the
real-valued weights of `π₀ : PMF ι`, `hedgeDist` coincides pointwise with
`ProbabilityTheory.hedgeWeight`. -/
theorem hedgeDist_eq_hedgeWeight (π₀ : PMF ι) (ℓ : ℕ → ι → ℝ) (η : ℝ) (t : ℕ) (i : ι) :
    hedgeDist (fun j ↦ (π₀ j).toReal) ℓ η t i = ProbabilityTheory.hedgeWeight π₀ ℓ η t i := by
  simp only [hedgeDist_def, hedgeWeights_eq_mul_exp, ProbabilityTheory.hedgeWeight_def,
    ProbabilityTheory.cumExpertLoss_def]

/-- Bridge between `hedgeRegret` and `ProbabilityTheory.cumLearnerLoss` / `cumExpertLoss`. -/
theorem hedgeRegret_eq_cumLearnerLoss_sub (ℓ : ℕ → ι → ℝ) (p : ℕ → PMF ι) (T : ℕ) (iStar : ι) :
    hedgeRegret ℓ (fun t i ↦ (p t i).toReal) T iStar =
      ProbabilityTheory.cumLearnerLoss ℓ p T - ProbabilityTheory.cumExpertLoss ℓ T iStar := by
  simp only [hedgeRegret_def, ProbabilityTheory.cumLearnerLoss_def,
    ProbabilityTheory.cumExpertLoss_def, Finset.sum_sub_distrib]

/-- Bridge between the worst-case expert regret `Finset.univ.sup' ... (hedgeRegret ℓ p T)` and
`ProbabilityTheory.externalRegret`. -/
theorem sup_hedgeRegret_eq_externalRegret [Nonempty ι] (ℓ : ℕ → ι → ℝ) (p : ℕ → PMF ι) (T : ℕ) :
    Finset.univ.sup' Finset.univ_nonempty (hedgeRegret ℓ (fun t i ↦ (p t i).toReal) T) =
      ProbabilityTheory.externalRegret ℓ p T := by
  rw [ProbabilityTheory.externalRegret_def]
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i hi ↦ ?_
    rw [hedgeRegret_eq_cumLearnerLoss_sub]
    exact sub_le_sub_left (Finset.inf'_le (ProbabilityTheory.cumExpertLoss ℓ T) hi) _
  · rw [sub_le_iff_le_add]
    have hle : ProbabilityTheory.cumLearnerLoss ℓ p T -
        Finset.univ.sup' Finset.univ_nonempty (hedgeRegret ℓ (fun t j ↦ (p t j).toReal) T) ≤
        Finset.univ.inf' Finset.univ_nonempty (ProbabilityTheory.cumExpertLoss ℓ T) := by
      refine Finset.le_inf' Finset.univ_nonempty (ProbabilityTheory.cumExpertLoss ℓ T) fun i hi ↦ ?_
      have hsup := Finset.le_sup' (hedgeRegret ℓ (fun t j ↦ (p t j).toReal) T) hi
      rw [hedgeRegret_eq_cumLearnerLoss_sub] at hsup; linarith
    linarith

/-- **General learning-rate Hedge / Multiplicative Weights regret bound**:
for `K = Fintype.card ι` (`1 ≤ K`), uniform initial weights `w₀ := fun _ ↦ 1`, losses
`ℓ t i ∈ [0, 1]`, and `η > 0`,
`hedgeRegret ℓ (hedgeDist (fun _ ↦ 1) ℓ η) T iStar ≤ Real.log K / η + (T : ℝ) * η / 8`. -/
theorem hedge_multiplicativeWeights_regret_le {ℓ : ℕ → ι → ℝ} {T : ℕ} {η : ℝ}
    (hK : 1 ≤ Fintype.card ι) (hℓ : ∀ t < T, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1)
    (hη : 0 < η) (iStar : ι) :
    hedgeRegret ℓ (hedgeDist (fun _ ↦ 1) ℓ η) T iStar ≤
      Real.log (Fintype.card ι) / η + (T : ℝ) * η / 8 := by
  let w₀ : ι → ℝ := fun _ ↦ 1; have hw₀ : ∀ i : ι, 0 ≤ w₀ i := fun _ ↦ zero_le_one
  have hsum₀ : 0 < ∑ i : ι, w₀ i := by simpa [w₀] using Nat.cast_pos (α := ℝ).mpr hK
  let W : ℕ → ℝ := fun t ↦ ∑ i, hedgeWeights w₀ ℓ η t i
  have hW_pos : ∀ t, 0 < W t := fun t ↦ hedgeWeights_sum_pos hw₀ hsum₀ ℓ η t
  have hW0 : W 0 = (Fintype.card ι : ℝ) := by simp [W, w₀]
  have hstep : ∀ t < T, Real.log (W (t + 1)) - Real.log (W t) ≤
      -η * (∑ i, hedgeDist w₀ ℓ η t i * ℓ t i) + η ^ 2 / 8 := fun t ht ↦ by
    have hratio : W (t + 1) / W t = ∑ i, hedgeDist w₀ ℓ η t i * Real.exp (-η * ℓ t i) := by
      simp only [W, hedgeDist_def, div_mul_eq_mul_div, ← Finset.sum_div, hedgeWeights_succ]
    have hhoeff :=
      hoeffding_mgf_bound (hedgeDist_mem_stdSimplex_weights hw₀ hsum₀ ℓ η t) (hℓ t ht) η
    rw [← hratio, Real.log_div (hW_pos (t + 1)).ne' (hW_pos t).ne'] at hhoeff
    linarith [show η ^ 2 * ((1 : ℝ) - 0) ^ 2 / 8 = η ^ 2 / 8 by ring]
  have htel_aux : ∀ n ≤ T, Real.log (W n) - Real.log (W 0) ≤
      -η * (∑ t ∈ Finset.range n, ∑ i, hedgeDist w₀ ℓ η t i * ℓ t i) + (n : ℝ) * (η ^ 2 / 8) := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h_ih := ih (Nat.le_of_succ_le hn); have h_last := hstep n (Nat.lt_of_succ_le hn)
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      linarith [show -η * ((∑ t ∈ Finset.range n, ∑ i, hedgeDist w₀ ℓ η t i * ℓ t i) +
          ∑ i, hedgeDist w₀ ℓ η n i * ℓ n i) + ((n : ℝ) + 1) * (η ^ 2 / 8) =
          (-η * ∑ t ∈ Finset.range n, ∑ i, hedgeDist w₀ ℓ η t i * ℓ t i + (n : ℝ) * (η ^ 2 / 8)) +
          (-η * ∑ i, hedgeDist w₀ ℓ η n i * ℓ n i + η ^ 2 / 8) by ring]
  have htel := htel_aux T le_rfl
  have hlower : -η * (∑ t ∈ Finset.range T, ℓ t iStar) ≤ Real.log (W T) := by
    have hle_sum : hedgeWeights w₀ ℓ η T iStar ≤ W T := Finset.single_le_sum (fun i _ ↦ by
      rw [hedgeWeights_eq_mul_exp]
      exact mul_nonneg (hw₀ i) (Real.exp_pos _).le) (Finset.mem_univ iStar)
    rw [hedgeWeights_eq_mul_exp, show w₀ iStar = 1 from rfl, one_mul] at hle_sum
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hle_sum
  have hmul_reg : η * hedgeRegret ℓ (hedgeDist w₀ ℓ η) T iStar ≤
      Real.log (Fintype.card ι) + (T : ℝ) * (η ^ 2 / 8) := by
    rw [show hedgeRegret ℓ (hedgeDist w₀ ℓ η) T iStar =
        (∑ t ∈ Finset.range T, ∑ i, hedgeDist w₀ ℓ η t i * ℓ t i) -
          ∑ t ∈ Finset.range T, ℓ t iStar by simp only [hedgeRegret_def, Finset.sum_sub_distrib]]
    rw [hW0] at htel; linarith
  have hdiv := (le_div_iff₀' hη).mpr hmul_reg
  rwa [show (Real.log (Fintype.card ι) + (T : ℝ) * (η ^ 2 / 8)) / η =
      Real.log (Fintype.card ι) / η + (T : ℝ) * η / 8 by field_simp [hη.ne']] at hdiv

/-- **Optimal-learning-rate Hedge / Multiplicative Weights `√((T/2) log K)` regret bound** for
`1 ≤ T`, `1 ≤ K = Fintype.card ι`, losses `ℓ t i ∈ [0, 1]`, and `η = √(8 log K / T)`. -/
theorem hedge_multiplicativeWeights_regret_sqrtLogK {ℓ : ℕ → ι → ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hK : 1 ≤ Fintype.card ι) (hℓ : ∀ t < T, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1)
    (iStar : ι) :
    let η := Real.sqrt (8 * Real.log (Fintype.card ι) / T)
    hedgeRegret ℓ (hedgeDist (fun _ ↦ 1) ℓ η) T iStar ≤
      Real.sqrt (((T : ℝ) / 2) * Real.log (Fintype.card ι)) := by
  intro η
  rcases eq_or_lt_of_le hK with hK1 | hK2
  · have hlog1 : Real.log (Fintype.card ι) = 0 := by rw [← hK1]; simp
    have hη0 : η = 0 := by simp [η, hlog1]
    have hd1 : ∀ t i, hedgeDist (fun _ : ι ↦ (1 : ℝ)) ℓ 0 t i = 1 := fun t i ↦ by
      simp [hedgeDist_def, hedgeWeights_eq_mul_exp, ← hK1]
    have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hreg0 : hedgeRegret ℓ (hedgeDist (fun _ ↦ 1) ℓ 0) T iStar = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by
        rw [Finset.sum_eq_single iStar (fun i _ hi ↦ absurd (Subsingleton.elim i iStar) hi)
          (fun hi ↦ absurd (Finset.mem_univ iStar) hi), hd1, one_mul, sub_self]
    rw [hη0, hreg0, hlog1]; simp
  · have hlog_pos : 0 < Real.log (Fintype.card ι) := Real.log_pos (by exact_mod_cast hK2)
    have hT_pos_real : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hη_pos : 0 < η := Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) hlog_pos) hT_pos_real)
    have hbound := hedge_multiplicativeWeights_regret_le hK hℓ hη_pos iStar
    have hη_sq : η ^ 2 = 8 * Real.log (Fintype.card ι) / T :=
      Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hlog_pos.le) hT_pos_real.le)
    have hlog_eq : Real.log (Fintype.card ι) = (T : ℝ) * η ^ 2 / 8 := by
      rw [hη_sq]; field_simp [hT_pos_real.ne']
    have hsum_eq : Real.log (Fintype.card ι) / η + (T : ℝ) * η / 8 = (T : ℝ) * η / 4 := by
      rw [hlog_eq]; field_simp [hη_pos.ne']; ring
    have hsqrt_eq : (T : ℝ) * η / 4 = Real.sqrt (((T : ℝ) / 2) * Real.log (Fintype.card ι)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (T : ℝ) * η / 4)]
      congr 1; rw [show ((T : ℝ) * η / 4) ^ 2 = (T : ℝ) ^ 2 * η ^ 2 / 16 by ring, hη_sq]
      field_simp [hT_pos_real.ne']; ring
    linarith

end Hedge

/-! ### 5. Online Gradient Descent (Zinkevich & Hazan–Agarwal–Kale) -/

section OnlineGradientDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Pythagorean inequality for `Optimization.metricProj`** onto a closed convex set `K`. -/
theorem norm_metricProj_sub_sq_add_le {K : Set H}
    (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K) (y : H) {u : H} (hu : u ∈ K) :
    ‖Optimization.metricProj K y - u‖ ^ 2 + ‖y - Optimization.metricProj K y‖ ^ 2 ≤
      ‖y - u‖ ^ 2 := by
  set p := Optimization.metricProj K y
  have hinner : ⟪y - p, u - p⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_metricProj_le_zero hne hclosed hconv y hu
  have hexp : ‖y - u‖ ^ 2 = ‖y - p‖ ^ 2 - 2 * ⟪y - p, u - p⟫_ℝ + ‖u - p‖ ^ 2 := by
    rw [show y - u = (y - p) - (u - p) by abel, norm_sub_sq_real]
  rw [norm_sub_rev u p] at hexp; linarith

/-- **Non-expansiveness of `Optimization.metricProj`** onto a closed convex set `K`. -/
theorem norm_metricProj_sub_sq_le {K : Set H}
    (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K) (y : H) {u : H} (hu : u ∈ K) :
    ‖Optimization.metricProj K y - u‖ ^ 2 ≤ ‖y - u‖ ^ 2 := by
  linarith [norm_metricProj_sub_sq_add_le hne hclosed hconv y hu,
    sq_nonneg ‖y - Optimization.metricProj K y‖]

omit [CompleteSpace H] in
/-- **Pythagorean non-expansiveness for `Submodule.orthogonalProjectionOnto`** on `S`. -/
theorem norm_submodule_orthogonalProjection_sub_sq_le (S : Submodule ℝ H)
    [S.HasOrthogonalProjection] (y : H) {u : H} (hu : u ∈ S) :
    ‖(S.orthogonalProjectionOnto y : H) - u‖ ^ 2 ≤ ‖y - u‖ ^ 2 := by
  have hpyth := S.norm_sq_eq_add_norm_sq_projection (y - u)
  have hu_proj : S.orthogonalProjectionOnto u = ⟨u, hu⟩ :=
    S.orthogonalProjectionOnto_mem_subspace_eq_self ⟨u, hu⟩
  have hnorm : ‖S.orthogonalProjectionOnto (y - u)‖ = ‖(S.orthogonalProjectionOnto y : H) - u‖ := by
    change ‖(S.orthogonalProjectionOnto (y - u) : H)‖ = _; rw [map_sub, Submodule.coe_sub, hu_proj]
  rw [hnorm] at hpyth; linarith [sq_nonneg ‖Sᗮ.orthogonalProjectionOnto (y - u)‖]

/-- Single step of Projected Online Gradient Descent on `K` using `Optimization.metricProj`. -/
@[expose] noncomputable def ogdStep (K : Set H) (η : ℝ) (x g : H) : H :=
  Optimization.metricProj K (x - η • g)

/-- Definitional unfolding of `ogdStep`. -/
theorem ogdStep_def (K : Set H) (η : ℝ) (x g : H) :
    ogdStep K η x g = Optimization.metricProj K (x - η • g) := rfl

/-- Projected Online Gradient Descent iterate sequence `x : ℕ → H` starting from `x₀`. -/
@[expose] noncomputable def ogdIterate (K : Set H) (η : ℕ → ℝ) (g : ℕ → H) (x₀ : H) : ℕ → H
  | 0 => x₀
  | t + 1 => ogdStep K (η t) (ogdIterate K η g x₀ t) (g t)

/-- Initial iterate of `ogdIterate` equals `x₀`. -/
@[simp] theorem ogdIterate_zero (K : Set H) (η : ℕ → ℝ) (g : ℕ → H) (x₀ : H) :
    ogdIterate K η g x₀ 0 = x₀ := rfl

/-- Recursive update of `ogdIterate`. -/
@[simp] theorem ogdIterate_succ (K : Set H) (η : ℕ → ℝ) (g : ℕ → H) (x₀ : H) (t : ℕ) :
    ogdIterate K η g x₀ (t + 1) = ogdStep K (η t) (ogdIterate K η g x₀ t) (g t) := rfl

/-- Feasibility of all `ogdIterate` iterates in `K` for `x₀ ∈ K`. -/
theorem ogdIterate_mem {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K)
    (η : ℕ → ℝ) (g : ℕ → H) {x₀ : H} (hx₀ : x₀ ∈ K) (t : ℕ) : ogdIterate K η g x₀ t ∈ K := by
  induction t with
  | zero => exact hx₀
  | succ _ _ => exact Optimization.metricProj_mem hne hclosed hconv _

private theorem ogd_one_step_inner_le {K : Set H}
    (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K)
    {x u g : H} {η : ℝ} (hu : u ∈ K) (hη : 0 < η) :
    ⟪g, x - u⟫_ℝ ≤ (‖x - u‖ ^ 2 - ‖ogdStep K η x g - u‖ ^ 2) / (2 * η) + (η / 2) * ‖g‖ ^ 2 := by
  have hproj := norm_metricProj_sub_sq_le hne hclosed hconv (x - η • g) hu
  have hexp : ‖x - η • g - u‖ ^ 2 = ‖x - u‖ ^ 2 - 2 * η * ⟪g, x - u⟫_ℝ + η ^ 2 * ‖g‖ ^ 2 := by
    rw [show x - η • g - u = (x - u) - η • g by abel, norm_sub_sq_real, real_inner_smul_right,
      norm_smul, Real.norm_of_nonneg hη.le, real_inner_comm]; ring
  rw [ogdStep_def]; have h2η : 0 < 2 * η := by positivity
  have hdiv := (le_div_iff₀' h2η).mpr (by linarith :
    2 * η * ⟪g, x - u⟫_ℝ ≤ ‖x - u‖ ^ 2 - ‖Optimization.metricProj K (x - η • g) - u‖ ^ 2 +
      2 * η * ((η / 2) * ‖g‖ ^ 2))
  rwa [show (‖x - u‖ ^ 2 - ‖Optimization.metricProj K (x - η • g) - u‖ ^ 2 +
      2 * η * ((η / 2) * ‖g‖ ^ 2)) / (2 * η) =
      (‖x - u‖ ^ 2 - ‖Optimization.metricProj K (x - η • g) - u‖ ^ 2) / (2 * η) +
        (η / 2) * ‖g‖ ^ 2 by field_simp [h2η.ne']] at hdiv

/-- Constant-step Projected Online Gradient Descent regret bound on `K` of diameter `≤ D`. -/
theorem onlineGradientDescent_constStep_regret {K : Set H}
    (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K)
    {ℓ : ℕ → H → ℝ} {g : ℕ → H} {x₀ u : H} {T : ℕ} {D η : ℝ}
    (hD : 0 ≤ D) (hdiam : ∀ y ∈ K, ∀ z ∈ K, ‖y - z‖ ≤ D)
    (hx₀ : x₀ ∈ K) (hu : u ∈ K) (hη : 0 < η)
    (hℓ_conv : ∀ t < T, ConvexOn ℝ K (ℓ t))
    (hgrad : ∀ t < T, HasGradientAt (ℓ t) (g t) (ogdIterate K (fun _ ↦ η) g x₀ t)) :
    onlineRegret ℓ (ogdIterate K (fun _ ↦ η) g x₀) T u ≤
      D ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 := by
  let x := ogdIterate K (fun _ ↦ η) g x₀
  have hx_mem : ∀ t, x t ∈ K := ogdIterate_mem hne hclosed hconv _ _ hx₀
  have hlin_aux : ∀ n : ℕ, innerLinearizedRegret g x n u ≤
      (‖x 0 - u‖ ^ 2 - ‖x n - u‖ ^ 2) / (2 * η) + (η / 2) * ∑ t ∈ Finset.range n, ‖g t‖ ^ 2 :=
        fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := ogd_one_step_inner_le hne hclosed hconv (x := x n) (g := g n) hu hη
      rw [innerLinearizedRegret_succ, Finset.sum_range_succ, mul_add]
      have hx1 : ‖x (n + 1) - u‖ ^ 2 = ‖ogdStep K η (x n) (g n) - u‖ ^ 2 := rfl
      rw [← hx1] at hstep
      linarith [show (‖x 0 - u‖ ^ 2 - ‖x n - u‖ ^ 2) / (2 * η) +
          (‖x n - u‖ ^ 2 - ‖x (n + 1) - u‖ ^ 2) / (2 * η) =
          (‖x 0 - u‖ ^ 2 - ‖x (n + 1) - u‖ ^ 2) / (2 * η) by rw [← add_div]; ring]
  have hdiam0 : ‖x 0 - u‖ ^ 2 ≤ D ^ 2 := by
    rw [sq, sq]; exact mul_le_mul (hdiam (x 0) (hx_mem 0) u hu) (hdiam (x 0) (hx_mem 0) u hu)
      (norm_nonneg _) hD
  have hdiv_le : (‖x 0 - u‖ ^ 2 - ‖x T - u‖ ^ 2) / (2 * η) ≤ D ^ 2 / (2 * η) :=
    div_le_div_of_nonneg_right (by linarith [sq_nonneg ‖x T - u‖]) (by positivity)
  have hreg := onlineRegret_le_innerLinearizedRegret (fun t _ ↦ hx_mem t) hu hℓ_conv hgrad
  linarith [hlin_aux T]

/-- **Zinkevich's `O(D G √T)` Online Gradient Descent regret bound** for `η = D / (G * √T)`. -/
theorem onlineGradientDescent_zinkevich_regret {K : Set H}
    (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K)
    {ℓ : ℕ → H → ℝ} {g : ℕ → H} {x₀ u : H} {T : ℕ} {D G : ℝ}
    (hT : 0 < T) (hD : 0 < D) (hG : 0 < G)
    (hdiam : ∀ y ∈ K, ∀ z ∈ K, ‖y - z‖ ≤ D) (hx₀ : x₀ ∈ K) (hu : u ∈ K)
    (hℓ_conv : ∀ t < T, ConvexOn ℝ K (ℓ t))
    (hgrad : ∀ t < T,
      HasGradientAt (ℓ t) (g t) (ogdIterate K (fun _ ↦ D / (G * Real.sqrt T)) g x₀ t))
    (hg_norm : ∀ t < T, ‖g t‖ ≤ G) :
    let η := D / (G * Real.sqrt T)
    onlineRegret ℓ (ogdIterate K (fun _ ↦ η) g x₀) T u ≤ D * G * Real.sqrt T := by
  intro η
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hη_pos : 0 < η := div_pos hD (mul_pos hG hsqrt_pos)
  have hbase :=
    onlineGradientDescent_constStep_regret hne hclosed hconv hD.le hdiam hx₀ hu hη_pos hℓ_conv hgrad
  have hgrad_sum : ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 ≤ (T : ℝ) * G ^ 2 :=
    (Finset.sum_le_sum fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _)
      (hg_norm t (Finset.mem_range.mp ht)) 2).trans_eq (by simp)
  have halg : D ^ 2 / (2 * η) + (η / 2) * ((T : ℝ) * G ^ 2) = D * G * Real.sqrt T := by
    have hsq : Real.sqrt T ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
    dsimp only [η]; field_simp [hG.ne', hD.ne', hsqrt_pos.ne']; nlinarith [hsq]
  linarith [mul_le_mul_of_nonneg_left hgrad_sum (by positivity : 0 ≤ η / 2)]

/-- Tangent lower bound for a `μ`-strongly convex function `f` on `K` where
`HasGradientAt f g x`. -/
theorem strongConvexOn_sub_le_inner_sub {K : Set H} {μ : ℝ} {f : H → ℝ} {g x u : H}
    (hf : StrongConvexOn K μ f) (hx : x ∈ K) (hu : u ∈ K) (hg : HasGradientAt f g x) :
    f x - f u ≤ ⟪g, x - u⟫_ℝ - (μ / 2) * ‖x - u‖ ^ 2 := by
  simpa [innerSL_apply_apply] using
    strongConvexOn_sub_le_fderiv_sub hf hx hu (hasGradientAt_iff_hasFDerivAt_innerSL.mp hg)

private theorem sum_inv_add_one_le_one_add_log {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.range T, ((t : ℝ) + 1)⁻¹ ≤ 1 + Real.log T := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ T hT' ih =>
    rw [Finset.sum_range_succ]
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT'
    have hT1_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    have hlog_step := Real.one_sub_inv_le_log_of_pos (div_pos hT1_pos hT_pos)
    rw [show 1 - (((T : ℝ) + 1) / (T : ℝ))⁻¹ = ((T : ℝ) + 1)⁻¹ by
      field_simp [hT_pos.ne', hT1_pos.ne']; ring,
        Real.log_div hT1_pos.ne' hT_pos.ne'] at hlog_step
    push_cast; linarith

/-- **Hazan–Agarwal–Kale `O((G^2 / μ) log T)` strongly convex Online Gradient Descent regret
bound** for `1 ≤ T`, `μ > 0`, `‖g t‖ ≤ G`, and `η t = 1 / (μ * (t + 1))`. -/
theorem onlineGradientDescent_stronglyConvex_regret {K : Set H}
    (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K)
    {ℓ : ℕ → H → ℝ} {g : ℕ → H} {x₀ u : H} {T : ℕ} {μ G : ℝ}
    (hT : 1 ≤ T) (hμ : 0 < μ) (hG : 0 ≤ G) (hx₀ : x₀ ∈ K) (hu : u ∈ K)
    (hℓ_sc : ∀ t < T, StrongConvexOn K μ (ℓ t))
    (hgrad : ∀ t < T, HasGradientAt (ℓ t) (g t)
      (ogdIterate K (fun s ↦ 1 / (μ * ((s : ℝ) + 1))) g x₀ t))
    (hg_norm : ∀ t < T, ‖g t‖ ≤ G) :
    let η : ℕ → ℝ := fun t ↦ 1 / (μ * ((t : ℝ) + 1))
    onlineRegret ℓ (ogdIterate K η g x₀) T u ≤ (G ^ 2 / (2 * μ)) * (1 + Real.log T) := by
  intro η
  let x := ogdIterate K η g x₀
  have hx_mem : ∀ t, x t ∈ K := ogdIterate_mem hne hclosed hconv η g hx₀
  have hη_pos : ∀ t : ℕ, 0 < η t := fun t ↦ by dsimp only [η]; positivity
  have hstep : ∀ t < T, ℓ t (x t) - ℓ t u ≤
      (μ * (t : ℝ) / 2) * ‖x t - u‖ ^ 2 - (μ * ((t : ℝ) + 1) / 2) * ‖x (t + 1) - u‖ ^ 2 +
        (G ^ 2 / (2 * μ)) * ((t : ℝ) + 1)⁻¹ := fun t ht ↦ by
    have hsc := strongConvexOn_sub_le_inner_sub (hℓ_sc t ht) (hx_mem t) hu (hgrad t ht)
    have hproj := ogd_one_step_inner_le hne hclosed hconv (x := x t) (g := g t) hu (hη_pos t)
    have hx1 : ‖x (t + 1) - u‖ ^ 2 = ‖ogdStep K (η t) (x t) (g t) - u‖ ^ 2 := rfl
    rw [← hx1] at hproj
    have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hcoeff : (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) / (2 * η t) - (μ / 2) * ‖x t - u‖ ^ 2 =
        (μ * (t : ℝ) / 2) * ‖x t - u‖ ^ 2 - (μ * ((t : ℝ) + 1) / 2) * ‖x (t + 1) - u‖ ^ 2 := by
      dsimp only [η]; field_simp [hμ.ne', ht1_pos.ne']; ring
    have hg2 : ‖g t‖ ^ 2 ≤ G ^ 2 := by
      rw [sq, sq]; exact mul_le_mul (hg_norm t ht) (hg_norm t ht) (norm_nonneg _) hG
    have hmul := mul_le_mul_of_nonneg_left hg2 (div_nonneg (hη_pos t).le zero_le_two)
    have hrew : (η t / 2) * G ^ 2 = (G ^ 2 / (2 * μ)) * ((t : ℝ) + 1)⁻¹ := by
      dsimp only [η]; field_simp [hμ.ne', ht1_pos.ne']
    linarith
  have htel_aux : ∀ n ≤ T, onlineRegret ℓ x n u ≤
      -(μ * (n : ℝ) / 2) * ‖x n - u‖ ^ 2 +
        (G ^ 2 / (2 * μ)) * ∑ t ∈ Finset.range n, ((t : ℝ) + 1)⁻¹ := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h_ih := ih (Nat.le_of_succ_le hn); have h_last := hstep n (Nat.lt_of_succ_le hn)
      rw [onlineRegret_succ, Finset.sum_range_succ, mul_add]; push_cast; linarith
  have htel := htel_aux T le_rfl
  have hdrop : -(μ * (T : ℝ) / 2) * ‖x T - u‖ ^ 2 ≤ 0 := by
    linarith [show 0 ≤ (μ * (T : ℝ) / 2) * ‖x T - u‖ ^ 2 by positivity]
  linarith [mul_le_mul_of_nonneg_left (sum_inv_add_one_le_one_add_log hT)
    (by positivity : 0 ≤ G ^ 2 / (2 * μ))]

end OnlineGradientDescent

/-! ### 6. Online-to-Batch Conversion (Cesa-Bianchi–Conconi–Gentile) -/

section OnlineToBatch

/-- Uniform Cesàro average `(T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, x t` of the first `T` iterates. -/
@[expose] noncomputable def averagedIterate {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x : ℕ → E) (T : ℕ) : E := (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, x t

/-- Definitional unfolding of `averagedIterate`. -/
theorem averagedIterate_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (x : ℕ → E) (T : ℕ) :
    averagedIterate x T = (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, x t := rfl

/-- Zero-horizon averaged iterate vanishes. -/
@[simp] theorem averagedIterate_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] (x : ℕ → E) :
    averagedIterate x 0 = 0 := by simp [averagedIterate_def]

/-- Feasibility of `averagedIterate x T` in a convex set `K` for `0 < T`. -/
theorem averagedIterate_mem_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hK : Convex ℝ K) {x : ℕ → E} {T : ℕ} (hT : 0 < T) (hx : ∀ t < T, x t ∈ K) :
    averagedIterate x T ∈ K := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hw_sum : ∑ _t ∈ Finset.range T, (T : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hT_pos.ne']
  rw [averagedIterate_def, Finset.smul_sum]
  exact hK.sum_mem (fun _ _ ↦ inv_nonneg.mpr hT_pos.le) hw_sum
    (fun t ht ↦ hx t (Finset.mem_range.mp ht))

/-- **Deterministic Cesa-Bianchi–Conconi–Gentile online-to-batch Jensen bound** for `0 < T`. -/
theorem onlineToBatch_convex_excessRisk {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} {F : E → ℝ} {x : ℕ → E} {T : ℕ} {u : E}
    (hT : 0 < T) (hF : ConvexOn ℝ K F) (hx : ∀ t < T, x t ∈ K) :
    F (averagedIterate x T) - F u ≤ (T : ℝ)⁻¹ * onlineRegret (fun _ ↦ F) x T u := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hw_sum : ∑ _t ∈ Finset.range T, (T : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hT_pos.ne']
  have hjensen := hF.map_sum_le (t := Finset.range T) (w := fun _ ↦ (T : ℝ)⁻¹) (p := x)
    (fun _ _ ↦ inv_nonneg.mpr hT_pos.le) hw_sum (fun t ht ↦ hx t (Finset.mem_range.mp ht))
  rw [show (∑ t ∈ Finset.range T, (T : ℝ)⁻¹ • x t) = averagedIterate x T by
    rw [averagedIterate_def, Finset.smul_sum]] at hjensen
  have hFu : F u = ∑ _t ∈ Finset.range T, (T : ℝ)⁻¹ * F u := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hT_pos.ne', one_mul]
  have hreg : (T : ℝ)⁻¹ * onlineRegret (fun _ ↦ F) x T u =
      (∑ t ∈ Finset.range T, (T : ℝ)⁻¹ * F (x t)) - ∑ _t ∈ Finset.range T, (T : ℝ)⁻¹ * F u := by
    simp only [onlineRegret_def, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
  simp only [smul_eq_mul] at hjensen; linarith

/-- Past-sample filtration `⨆ s ∈ {s : ℕ | s < t}, MeasurableSpace.comap (ξ s) ‹MeasurableSpace Ξ›`
generated by the samples observed strictly prior to round `t`. -/
@[expose, instance_reducible] def pastSampleFiltration {Ω Ξ : Type*} [mΞ : MeasurableSpace Ξ]
    (ξ : ℕ → Ω → Ξ) (t : ℕ) : MeasurableSpace Ω :=
  ⨆ s ∈ ({s : ℕ | s < t} : Set ℕ), MeasurableSpace.comap (ξ s) mΞ

/-- Definitional unfolding of `pastSampleFiltration`. -/
theorem pastSampleFiltration_def {Ω Ξ : Type*} [mΞ : MeasurableSpace Ξ] (ξ : ℕ → Ω → Ξ) (t : ℕ) :
    pastSampleFiltration ξ t =
      ⨆ s ∈ ({s : ℕ | s < t} : Set ℕ), MeasurableSpace.comap (ξ s) mΞ := rfl

private theorem integrable_range_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} {T : ℕ} (hf : ∀ t < T, Integrable (f t) P) :
    Integrable (fun ω ↦ ∑ t ∈ Finset.range T, f t ω) P := by
  induction T with
  | zero => simp
  | succ T ih =>
    exact ((ih fun t ht ↦ hf t (Nat.lt_succ_of_lt ht)).add (hf T (Nat.lt_succ_self T))).congr
      (ae_of_all _ fun ω ↦ (Finset.sum_range_succ (fun t ↦ f t ω) T).symm)

private theorem integral_range_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} {T : ℕ} (hf : ∀ t < T, Integrable (f t) P) :
    ∫ ω, (∑ t ∈ Finset.range T, f t ω) ∂P = ∑ t ∈ Finset.range T, ∫ ω, f t ω ∂P := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hprev : ∀ t < T, Integrable (f t) P := fun t ht ↦ hf t (Nat.lt_succ_of_lt ht)
    simp only [Finset.sum_range_succ]
    rw [integral_add (integrable_range_sum hprev) (hf T (Nat.lt_succ_self T)), ih hprev]

/-- **Stochastic Cesa-Bianchi–Conconi–Gentile online-to-batch expectation bound** for i.i.d.
samples `ξ`, bounded convex measurable loss `loss`, and `pastSampleFiltration`-adapted `x`. -/
theorem onlineToBatch_expected_excessRisk
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace E]
    [AddCommGroup E] [Module ℝ E] [MeasurableAdd₂ E] [MeasurableSMul ℝ E]
    (P : Measure Ω) [IsProbabilityMeasure P] [Nonempty Ω]
    {K : Set E} {ξ : ℕ → Ω → Ξ} {loss : E → Ξ → ℝ} {x : ℕ → Ω → E} {T : ℕ} {u : E} {M : ℝ}
    (hT : 0 < T) (hξ_meas : ∀ t : ℕ, Measurable (ξ t)) (hξ_indep : iIndepFun ξ P)
    (hξ_ident : ∀ t : ℕ, IdentDistrib (ξ t) (ξ 0) P P)
    (hloss_meas : Measurable (Function.uncurry loss)) (hloss_bdd : ∀ w ξ₀, |loss w ξ₀| ≤ M)
    (hloss_conv : ∀ ξ₀, ConvexOn ℝ K (fun w ↦ loss w ξ₀))
    (hx_mem : ∀ t < T, ∀ ω, x t ω ∈ K)
    (hx_past : ∀ t < T, Measurable[pastSampleFiltration ξ t] (x t)) :
    let F : E → ℝ := fun w ↦ ∫ ω, loss w (ξ 0 ω) ∂P
    ∫ ω, (F (averagedIterate (fun t ↦ x t ω) T) - F u) ∂P ≤
      (T : ℝ)⁻¹ * ∫ ω, onlineRegret (fun t w ↦ loss w (ξ t ω)) (fun t ↦ x t ω) T u ∂P := by
  intro F
  have mkInt : ∀ {f : Ω → ℝ}, Measurable f → (∀ ω, |f ω| ≤ M) → Integrable f P :=
    fun hfm hfb ↦ Integrable.of_bound hfm.aestronglyMeasurable M
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hfb ω)
  have hloss_int_w : ∀ w : E, Integrable (fun ω ↦ loss w (ξ 0 ω)) P := fun w ↦
    mkInt (hloss_meas.comp (measurable_const.prodMk (hξ_meas 0))) (fun ω ↦ hloss_bdd w (ξ 0 ω))
  have hF_conv : ConvexOn ℝ K F := by
    refine ⟨(hloss_conv (ξ 0 (Classical.arbitrary Ω))).1, fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_⟩
    simp only [F, smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hloss_int_w w₁).const_mul a) ((hloss_int_w w₂).const_mul b)]
    exact integral_mono_ae (hloss_int_w (a • w₁ + b • w₂))
      (((hloss_int_w w₁).const_mul a).add ((hloss_int_w w₂).const_mul b))
      (ae_of_all _ fun ω ↦ by simpa [smul_eq_mul] using (hloss_conv (ξ 0 ω)).2 hw₁ hw₂ ha hb hab)
  have hF_meas : Measurable F :=
    (hloss_meas.comp (measurable_fst.prodMk ((hξ_meas 0).comp measurable_snd)) :
      Measurable (Function.uncurry fun (w : E) (ω : Ω) ↦ loss w (ξ 0 ω))).stronglyMeasurable
        |>.integral_prod_right'.measurable
  have hx_amb : ∀ t < T, Measurable (x t) := fun t ht ↦
    (hx_past t ht).mono (iSup₂_le fun s _ ↦ (hξ_meas s).comap_le) le_rfl
  have hF_bdd : ∀ w : E, |F w| ≤ M := fun w ↦ by
    rw [← Real.norm_eq_abs]
    calc ‖∫ ω', loss w (ξ 0 ω') ∂P‖ ≤ ∫ ω', ‖loss w (ξ 0 ω')‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ _ω', M ∂P := integral_mono_ae (hloss_int_w w).norm (integrable_const M)
          (ae_of_all _ fun ω' ↦ by simpa [Real.norm_eq_abs] using hloss_bdd w (ξ 0 ω'))
      _ = M := by simp
  have hF_int_step : ∀ t < T, Integrable (fun ω ↦ F (x t ω)) P := fun t ht ↦
    mkInt (hF_meas.comp (hx_amb t ht)) (fun ω ↦ hF_bdd (x t ω))
  have hloss_step_int : ∀ t < T, Integrable (fun ω ↦ loss (x t ω) (ξ t ω)) P := fun t ht ↦
    mkInt (hloss_meas.comp ((hx_amb t ht).prodMk (hξ_meas t))) (fun ω ↦ hloss_bdd (x t ω) (ξ t ω))
  have hloss_u_int : ∀ t < T, Integrable (fun ω ↦ loss u (ξ t ω)) P := fun t _ ↦
    mkInt (hloss_meas.comp (measurable_const.prodMk (hξ_meas t))) (fun ω ↦ hloss_bdd u (ξ t ω))
  have hexp_eq : ∀ t < T, ∫ ω, loss (x t ω) (ξ t ω) ∂P = ∫ ω, F (x t ω) ∂P := fun t ht ↦ by
    have hdisj : Disjoint ({s : ℕ | s < t} : Set ℕ) ({t} : Set ℕ) :=
      Set.disjoint_singleton_right.mpr (lt_irrefl t)
    have hindep_m : Indep (pastSampleFiltration ξ t)
        (MeasurableSpace.comap (ξ t) ‹MeasurableSpace Ξ›) P := by
      simpa [pastSampleFiltration] using
        indep_iSup_of_disjoint (fun s ↦ (hξ_meas s).comap_le) hξ_indep hdisj
    have hindep_xt : IndepFun (x t) (ξ t) P := (IndepFun_iff_Indep (x t) (ξ t) P).mpr
      (indep_of_indep_of_le_left hindep_m (hx_past t ht).comap_le)
    have hmap_prod : P.map (fun ω ↦ (x t ω, ξ t ω)) = (P.map (x t)).prod (P.map (ξ t)) :=
      (indepFun_iff_map_prod_eq_prod_map_map (hx_amb t ht).aemeasurable
        (hξ_meas t).aemeasurable).mp hindep_xt
    have hint_joint : Integrable (Function.uncurry loss) ((P.map (x t)).prod (P.map (ξ t))) := by
      rw [← hmap_prod]; exact (integrable_map_measure hloss_meas.aestronglyMeasurable
        ((hx_amb t ht).prodMk (hξ_meas t)).aemeasurable).mpr (hloss_step_int t ht)
    calc ∫ ω, loss (x t ω) (ξ t ω) ∂P
        = ∫ p : E × Ξ, Function.uncurry loss p ∂(P.map (fun ω ↦ (x t ω, ξ t ω))) := by
          rw [integral_map ((hx_amb t ht).prodMk (hξ_meas t)).aemeasurable
            hloss_meas.aestronglyMeasurable]; rfl
      _ = ∫ p : E × Ξ, Function.uncurry loss p ∂((P.map (x t)).prod (P.map (ξ t))) := by
          rw [hmap_prod]
      _ = ∫ w : E, (∫ ξ₀ : Ξ, loss w ξ₀ ∂(P.map (ξ t))) ∂(P.map (x t)) :=
          integral_prod (Function.uncurry loss) hint_joint
      _ = ∫ w : E, F w ∂(P.map (x t)) := integral_congr_ae (ae_of_all _ fun w ↦ by
          dsimp only
          have hmw : Measurable (loss w) := hloss_meas.comp (measurable_const.prodMk measurable_id)
          rw [(hξ_ident t).map_eq, integral_map (hξ_meas 0).aemeasurable hmw.aestronglyMeasurable])
      _ = ∫ ω, F (x t ω) ∂P := integral_map (hx_amb t ht).aemeasurable hF_meas.aestronglyMeasurable
  have hexp_u : ∀ t < T, ∫ ω, loss u (ξ t ω) ∂P = F u := fun t _ ↦
    ((hξ_ident t).comp (hloss_meas.comp (measurable_const.prodMk measurable_id))).integral_eq
  have havg_meas : Measurable (fun ω ↦ averagedIterate (fun t ↦ x t ω) T) :=
    (Finset.measurable_sum _ fun t ht ↦ hx_amb t (Finset.mem_range.mp ht)).const_smul (T : ℝ)⁻¹
  have hpt : ∫ ω, (F (averagedIterate (fun t ↦ x t ω) T) - F u) ∂P ≤
      ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (F (x t ω) - F u) ∂P :=
    integral_mono_ae ((mkInt (hF_meas.comp havg_meas) (fun ω ↦ hF_bdd _)).sub (integrable_const _))
      ((integrable_range_sum (f := fun t ω ↦ F (x t ω) - F u) fun t ht ↦
        (hF_int_step t ht).sub (integrable_const _)).const_mul _)
      (ae_of_all _ fun ω ↦ onlineToBatch_convex_excessRisk hT hF_conv (fun t ht ↦ hx_mem t ht ω))
  have hswap : ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (F (x t ω) - F u) ∂P =
      (T : ℝ)⁻¹ * ∫ ω, onlineRegret (fun t w ↦ loss w (ξ t ω)) (fun t ↦ x t ω) T u ∂P := by
    rw [integral_const_mul]; congr 1; simp only [onlineRegret_def]
    rw [integral_range_sum (f := fun t ω ↦ F (x t ω) - F u)
        fun t ht ↦ (hF_int_step t ht).sub (integrable_const _),
      integral_range_sum (f := fun t ω ↦ loss (x t ω) (ξ t ω) - loss u (ξ t ω))
        fun t ht ↦ (hloss_step_int t ht).sub (hloss_u_int t ht)]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' := Finset.mem_range.mp ht
    rw [integral_sub (hF_int_step t ht') (integrable_const _),
      integral_sub (hloss_step_int t ht') (hloss_u_int t ht'), hexp_eq t ht', hexp_u t ht']; simp
  linarith

end OnlineToBatch

/-! ### 7. Non-Vacuity & Sharpness Witnesses -/

section Witnesses

/-- **FTRL non-vacuity and sharpness witness on `ℝ`** attaining equality `1` at `T = 1`. -/
private theorem ftrl_real_tightness_witness :
    let ψ : ℝ → ℝ := fun z ↦ (1 / 2) * z ^ 2
    let g : ℕ → StrongDual ℝ ℝ := fun _ ↦ innerSL ℝ (1 : ℝ)
    let x : ℕ → ℝ := fun t ↦ -(t : ℝ)
    StrongConvexOn Set.univ 1 ψ ∧ IsFTRLSequence Set.univ ψ 1 g x ∧
      linearizedRegret g x 1 (-1) = 1 ∧
      (ψ (-1) - ψ (x 0)) / 1 + (1 / 2) * ∑ t ∈ Finset.range 1, ‖g t‖ ^ 2 = 1 := by
  intro ψ g x
  have hψ : StrongConvexOn Set.univ 1 ψ := ⟨convex_univ, fun y _ z _ a b _ _ hab ↦ by
    simp only [ψ, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have hdiff : a * ((1 / 2) * y ^ 2) + b * ((1 / 2) * z ^ 2) -
        a * b * (1 / 2 * (y - z) ^ 2) - (1 / 2) * (a * y + b * z) ^ 2 =
        (1 / 2) * (a * y ^ 2 + b * z ^ 2) * (1 - (a + b)) := by ring
    rw [hab, sub_self, mul_zero] at hdiff; linarith⟩
  have hx : IsFTRLSequence Set.univ ψ 1 g x := fun t ↦ ⟨Set.mem_univ _, fun z _ ↦ by
    change ftrlObjective ψ 1 g t (x t) ≤ ftrlObjective ψ 1 g t z
    simp only [ftrlObjective_apply, ψ, g, x, innerSL_apply_apply, RCLike.inner_apply, conj_trivial,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, inv_one, one_mul]
    nlinarith [sq_nonneg (z + (t : ℝ))]⟩
  have hnorm : ‖innerSL ℝ (1 : ℝ)‖ = 1 := by rw [innerSL_apply_norm]; norm_num
  exact ⟨hψ, hx, by simp [linearizedRegret_def, g, x, innerSL_apply_apply],
    by simp [ψ, x, g, hnorm]; norm_num⟩

/-- **Hedge non-vacuity witness on `Fin 2`** with losses `(0, 1)` at `T = 1`. -/
private theorem hedge_fin2_witness :
    let ℓ : ℕ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 0 else 1
    let η := Real.sqrt (8 * Real.log (Fintype.card (Fin 2)) / 1)
    (∀ t < 1, ∀ i : Fin 2, ℓ t i ∈ Set.Icc (0 : ℝ) 1) ∧
      hedgeRegret ℓ (hedgeDist (fun _ ↦ 1) ℓ η) 1 0 = 1 / 2 ∧
      hedgeRegret ℓ (hedgeDist (fun _ ↦ 1) ℓ η) 1 0 ≤
        Real.sqrt (((1 : ℝ) / 2) * Real.log (Fintype.card (Fin 2))) := by
  intro ℓ η
  have hℓ : ∀ t < 1, ∀ i : Fin 2, ℓ t i ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ _ i ↦ by fin_cases i <;> simp [ℓ]
  refine ⟨hℓ, ?_, by simpa only [Nat.cast_one] using
    hedge_multiplicativeWeights_regret_sqrtLogK (ℓ := ℓ) (T := 1) (by norm_num) (by simp) hℓ 0⟩
  simp only [hedgeRegret_def, Finset.range_one, Finset.sum_singleton, Fin.sum_univ_two,
    hedgeDist_def, hedgeWeights_zero, ℓ]; norm_num

/-- **Zinkevich OGD non-vacuity and sharpness witness on `ℝ`** attaining equality `2` at `T = 1`. -/
private theorem ogd_zinkevich_real_tightness_witness :
    let K : Set ℝ := Set.Icc (-1 : ℝ) 1
    let ℓ : ℕ → ℝ → ℝ := fun _ z ↦ z
    let g : ℕ → ℝ := fun _ ↦ 1
    let η : ℝ := 2 / (1 * Real.sqrt 1)
    K.Nonempty ∧ IsClosed K ∧ Convex ℝ K ∧ (∀ y ∈ K, ∀ z ∈ K, ‖y - z‖ ≤ 2) ∧
      (∀ t < 1, HasGradientAt (ℓ t) (g t) (ogdIterate K (fun _ ↦ η) g 1 t)) ∧
      onlineRegret ℓ (ogdIterate K (fun _ ↦ η) g 1) 1 (-1) = 2 ∧
      (2 : ℝ) * 1 * Real.sqrt 1 = 2 := by
  intro K ℓ g η
  refine ⟨⟨0, by simp [K]⟩, isClosed_Icc, convex_Icc (-1) 1, fun y hy z hz ↦ ?_,
    fun t _ ↦ ?_, by simp [onlineRegret_def, ℓ]; norm_num, by norm_num⟩
  · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hy.1, hy.2, hz.1, hz.2]
  · exact (hasDerivAt_id _).hasGradientAt'

/-- **Hazan–Agarwal–Kale strongly convex OGD witness on `ℝ`** attaining equality `1 / 2`
at `T = 1`. -/
private theorem ogd_stronglyConvex_real_tightness_witness :
    let K : Set ℝ := Set.Icc (-1 : ℝ) 1
    let ℓ : ℕ → ℝ → ℝ := fun _ z ↦ (1 / 2) * z ^ 2 + z
    let g : ℕ → ℝ := fun t ↦ ogdIterate K (fun s ↦ 1 / (1 * ((s : ℝ) + 1))) (fun _ ↦ 1) 0 t + 1
    StrongConvexOn K 1 (ℓ 0) ∧
      (∀ t < 1, HasGradientAt (ℓ t) (g t)
        (ogdIterate K (fun s ↦ 1 / (1 * ((s : ℝ) + 1))) g 0 t)) ∧
      onlineRegret ℓ (ogdIterate K (fun s ↦ 1 / (1 * ((s : ℝ) + 1))) g 0) 1 (-1) = 1 / 2 ∧
      ((1 : ℝ) ^ 2 / (2 * 1)) * (1 + Real.log 1) = 1 / 2 := by
  intro K ℓ g
  refine ⟨⟨convex_Icc (-1) 1, fun y _ z _ a b _ _ hab ↦ ?_⟩,
    fun t ht ↦ ?_, by simp [onlineRegret_def, ℓ]; norm_num, by simp⟩
  · simp only [ℓ, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have hdiff : a * ((1 / 2) * y ^ 2 + y) + b * ((1 / 2) * z ^ 2 + z) -
        a * b * (1 / 2 * (y - z) ^ 2) - ((1 / 2) * (a * y + b * z) ^ 2 + (a * y + b * z)) =
        (1 / 2) * (a * y ^ 2 + b * z ^ 2) * (1 - (a + b)) := by ring
    rw [hab, sub_self, mul_zero] at hdiff; linarith
  · obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
    have hg0 : g 0 = 1 := by simp [g]
    have hx0 : ogdIterate K (fun s ↦ 1 / (1 * ((s : ℝ) + 1))) g 0 0 = 0 := rfl
    rw [hg0, hx0]
    have hd1 : HasDerivAt (fun z : ℝ ↦ (1 / 2) * z ^ 2)
        ((1 / 2 : ℝ) * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ)
    have hd2 : HasDerivAt (fun z : ℝ ↦ (1 / 2) * z ^ 2 + z) 1 0 := by
      convert hd1.add (hasDerivAt_id (0 : ℝ)) using 1 <;> [ext z; skip] <;> norm_num
    exact hd2.hasGradientAt'

/-- **Online-to-batch non-vacuity and sharpness witness on `ℝ`** attaining equality `3 / 2`. -/
private theorem onlineToBatch_real_tightness_witness :
    let F : ℝ → ℝ := fun z ↦ z
    let x : ℕ → ℝ := fun t ↦ (t : ℝ) + 1
    ConvexOn ℝ Set.univ F ∧ averagedIterate x 2 = 3 / 2 ∧
      F (averagedIterate x 2) - F 0 = 3 / 2 ∧
      (2 : ℝ)⁻¹ * onlineRegret (fun _ ↦ F) x 2 0 = 3 / 2 := by
  intro F x
  exact ⟨convexOn_id convex_univ, by simp [averagedIterate_def, Finset.sum_range_succ, x]; norm_num,
    by simp [averagedIterate_def, Finset.sum_range_succ, x, F]; norm_num,
    by simp [onlineRegret_def, x, F]; norm_num⟩

/-- **Stochastic online-to-batch non-vacuity witness on an infinite i.i.d. Bernoulli space**:
on `Ω = ℕ → Bool` equipped with the infinite product of fair Bernoulli `(1/2)` measures,
the causal online learner `x 0 _ = 0`, `x (t + 1) ω = if ω 0 then -1/2 else 1/2` over `T = 2`
rounds satisfies all hypotheses of `onlineToBatch_expected_excessRisk` with `ξ 0 ω₁ ≠ ξ 0 ω₂`. -/
private theorem witness_onlineToBatch_expected_excessRisk :
    let Ω := ℕ → Bool
    let P : Measure Ω := Measure.infinitePi
      (fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
    let K : Set ℝ := Set.Icc (-1 : ℝ) 1
    let ξ : ℕ → Ω → Bool := fun t ω ↦ ω t
    let loss : ℝ → Bool → ℝ := fun w b ↦ max (-1) (min 1 w) * (if b then 1 else -1)
    let x : ℕ → Ω → ℝ := fun t ω ↦ match t with
      | 0 => 0
      | _ + 1 => if ω 0 then (-1 / 2 : ℝ) else 1 / 2
    IsProbabilityMeasure P ∧ (∃ ω₁ ω₂ : Ω, ξ 0 ω₁ ≠ ξ 0 ω₂) ∧
      (∀ t : ℕ, Measurable (ξ t)) ∧ iIndepFun ξ P ∧
      (∀ t : ℕ, IdentDistrib (ξ t) (ξ 0) P P) ∧ Measurable (Function.uncurry loss) ∧
      (∀ w b, |loss w b| ≤ 1) ∧ (∀ b, ConvexOn ℝ K (fun w ↦ loss w b)) ∧
      (∀ t < 2, ∀ ω, x t ω ∈ K) ∧ (∀ t < 2, Measurable[pastSampleFiltration ξ t] (x t)) := by
  intro Ω P K ξ loss x
  have hP : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have hξ_meas : ∀ t : ℕ, Measurable (ξ t) := fun t ↦ measurable_pi_apply t
  have hξ_indep : iIndepFun ξ P := by
    dsimp only [P, ξ]
    exact ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)
  have hξ_ident : ∀ t : ℕ, IdentDistrib (ξ t) (ξ 0) P P := fun t ↦
    { aemeasurable_fst := (hξ_meas t).aemeasurable
      aemeasurable_snd := (hξ_meas 0).aemeasurable
      map_eq := by
        dsimp only [P, ξ]; rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval] }
  have hloss_meas : Measurable (Function.uncurry loss) :=
    (measurable_const.max (measurable_const.min measurable_fst)).mul
      ((Measurable.ite (measurableSet_singleton true) measurable_const measurable_const).comp
        measurable_snd)
  have hloss_bdd : ∀ w b, |loss w b| ≤ 1 := fun w b ↦ by
    have hbs : |(if b then (1 : ℝ) else -1)| = 1 := by cases b <;> norm_num
    rw [abs_mul, hbs, mul_one]
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hloss_conv : ∀ b, ConvexOn ℝ K (fun w ↦ loss w b) := fun b ↦ by
    refine ⟨convex_Icc (-1 : ℝ) 1, fun u hu v hv a b' ha hb' hab' ↦ ?_⟩
    have hclip : ∀ z ∈ K, max (-1 : ℝ) (min 1 z) = z := fun z hz ↦ by
      rw [min_eq_right hz.2, max_eq_right hz.1]
    simp only [loss, hclip u hu, hclip v hv,
      hclip (a * u + b' * v) (convex_Icc (-1 : ℝ) 1 hu hv ha hb' hab'), smul_eq_mul]
    exact le_of_eq (by ring)
  have hx_mem : ∀ t < 2, ∀ ω, x t ω ∈ K := fun t _ ω ↦ by
    cases t with
    | zero => simp [x, K]
    | succ _ =>
      change (if ω 0 then (-1 / 2 : ℝ) else 1 / 2) ∈ Set.Icc (-1 : ℝ) 1; cases ω 0 <;> norm_num
  have hx_past : ∀ t < 2, Measurable[pastSampleFiltration ξ t] (x t) := fun t ht ↦ by
    cases t with
    | zero => exact measurable_const
    | succ s =>
      obtain rfl : s = 0 := by omega
      have hle : MeasurableSpace.comap (ξ 0) inferInstance ≤ pastSampleFiltration ξ 1 :=
        le_iSup₂ (f := fun k (_ : k ∈ ({k : ℕ | k < 1} : Set ℕ)) ↦
          MeasurableSpace.comap (ξ k) inferInstance) 0 (by simp)
      refine Measurable.mono ?_ hle le_rfl
      have h0m : Measurable[MeasurableSpace.comap (ξ 0) inferInstance] (ξ 0) :=
        comap_measurable (ξ 0)
      exact Measurable.ite (h0m (measurableSet_singleton true)) measurable_const measurable_const
  exact ⟨hP, ⟨fun _ ↦ true, fun _ ↦ false, by simp [ξ]⟩, hξ_meas, hξ_indep, hξ_ident,
    hloss_meas, hloss_bdd, hloss_conv, hx_mem, hx_past⟩

end Witnesses

end PaperLib.Optimization.Online.Regret
