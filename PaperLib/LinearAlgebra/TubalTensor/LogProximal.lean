module

public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Hilbert-Space Vector Subdifferentials and Scalar Log-Sum Proximal Calculus

This module develops two foundational components for non-convex spectral and tubal tensor
optimization:

1. **Hilbert-space Riesz vector subdifferentials** (`namespace VariationalAnalysis`):
   Fréchet (`frechetGrad`) and Mordukhovich limiting (`limitingGrad`) vector subdifferentials of
   real-valued functionals on real Hilbert spaces via `InnerProductSpace.toDual ℝ E`, including
   `ε`-ball and sequential characterizations, graph closure, Fermat rules, smooth perturbation
   invariance, smooth singleton collapse, positive scalar homogeneity, quadratic proximal Fermat
   stationarity, linear-isometry pullback, finite `PiLp 2` separable sum exactness, Lipschitz norm
   bounds, and universal nonemptiness in finite dimensions.
2. **Scalar log-sum proximal calculus** (`namespace TubalTensor`):
   The non-convex scalar log-sum proximal objective `logProxScalarObj`, symmetric extension
   `logProxSymmObj`, quadratic stationary discriminant `logProxDiscrim`, stationary thresholding
   operator `logStatThresh`, and global-comparison proximal operator `logGlobalProx`, together with
   universal global optimality and monotonicity of `logGlobalProx`, strict local optimality and
   monotonicity of `logStatThresh` when `τ = 0 ∨ ε ^ 2 ≤ τ`, phase-transition and
   experimental-parameter suboptimality counterexamples, negative-output and Fermat
   non-stationarity counterexamples across `0 < τ < ε ^ 2`, and universal coercive growth bounds.

## Main declarations

- `VariationalAnalysis.frechetGrad`, `VariationalAnalysis.limitingGrad`,
  `VariationalAnalysis.mem_frechetGrad_iff_eventually`,
  `VariationalAnalysis.mem_limitingGrad_iff_exists_seq`,
  `VariationalAnalysis.frechetGrad_subset_limitingGrad`,
  `VariationalAnalysis.isClosed_limitingGrad`, `VariationalAnalysis.mem_limitingGrad_of_tendsto`.
- `VariationalAnalysis.zero_mem_frechetGrad_of_isLocalMin`,
  `VariationalAnalysis.zero_mem_limitingGrad_of_isLocalMin`,
  `VariationalAnalysis.mem_frechetGrad_add_iff_of_hasFDerivAt`,
  `VariationalAnalysis.mem_frechetGrad_add_left_iff_of_hasFDerivAt`,
  `VariationalAnalysis.mem_limitingGrad_add_iff_of_hasFDerivAt`,
  `VariationalAnalysis.mem_limitingGrad_add_left_iff_of_hasFDerivAt`,
  `VariationalAnalysis.frechetGrad_eq_singleton_of_hasFDerivAt`,
  `VariationalAnalysis.frechetGrad_eq_singleton_of_contDiffAt`,
  `VariationalAnalysis.limitingGrad_eq_singleton_of_contDiffAt`,
  `VariationalAnalysis.mem_frechetGrad_const_mul_iff`,
  `VariationalAnalysis.mem_limitingGrad_const_mul_iff`,
  `VariationalAnalysis.frechetGrad_const`, `VariationalAnalysis.limitingGrad_const`,
  `VariationalAnalysis.hasFDerivAt_half_norm_sub_sq`,
  `VariationalAnalysis.contDiff_half_norm_sub_sq`,
  `VariationalAnalysis.sub_mem_frechetGrad_const_mul_of_isLocalMin`,
  `VariationalAnalysis.sub_mem_limitingGrad_const_mul_of_isLocalMin`,
  `VariationalAnalysis.inv_smul_sub_mem_frechetGrad_of_isLocalMin`,
  `VariationalAnalysis.inv_smul_sub_mem_limitingGrad_of_isLocalMin`.
- `VariationalAnalysis.mem_frechetGrad_comp_linearIsometryEquiv`,
  `VariationalAnalysis.mem_limitingGrad_comp_linearIsometryEquiv`,
  `VariationalAnalysis.mem_frechetGrad_sum_piLp_iff`,
  `VariationalAnalysis.mem_limitingGrad_sum_piLp_iff_of_continuousAt`,
  `VariationalAnalysis.norm_le_of_mem_frechetGrad_of_lipschitzWith`,
  `VariationalAnalysis.norm_le_of_mem_limitingGrad_of_lipschitzWith`,
  `VariationalAnalysis.nonempty_limitingGrad_of_lipschitzWith`.
- `TubalTensor.logProxScalarObj`, `TubalTensor.logProxSymmObj`, `TubalTensor.logProxC1`,
  `TubalTensor.logProxDiscrim`, `TubalTensor.logProxDiscrim_eq_sq_sub`,
  `TubalTensor.logProxRoot`, `TubalTensor.logStatThresh`, `TubalTensor.logGlobalProx`.
- `TubalTensor.logGlobalProx_nonneg`, `TubalTensor.logGlobalProx_of_tau_zero`,
  `TubalTensor.logGlobalProx_zero`, `TubalTensor.logProxScalarObj_logGlobalProx_le`,
  `TubalTensor.monotoneOn_logGlobalProx`, `TubalTensor.logStatThresh_nonneg`,
  `TubalTensor.logStatThresh_zero`, `TubalTensor.logStatThresh_of_tau_zero`,
  `TubalTensor.exists_pos_forall_lt_logProxScalarObj_logStatThresh`,
  `TubalTensor.isLocalMinOn_logStatThresh`, `TubalTensor.isLocalMin_logProxSymmObj_logStatThresh`,
  `TubalTensor.monotoneOn_logStatThresh`, `TubalTensor.logStatThresh_eq_logGlobalProx`.
- `TubalTensor.logStatThresh_four_one`, `TubalTensor.logGlobalProx_four_one`,
  `TubalTensor.logProxScalarObj_zero_lt_logStatThresh_four_one`,
  `TubalTensor.logProxScalarObj_zero_lt_logStatThresh_quarter_ten_inv_pow_eight`,
  `TubalTensor.logProxDiscrim_one_two`, `TubalTensor.logStatThresh_one_two`,
  `TubalTensor.deriv_logProxSymmObj_one_two`, `TubalTensor.deriv_logProxScalarObj_one_two`,
  `TubalTensor.exists_pos_logStatThresh_neg_of_lt_sq`,
  `TubalTensor.le_two_mul_abs_logStatThresh_add`, `TubalTensor.le_two_mul_logGlobalProx_add`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology NNReal InnerProductSpace ContDiff

/-! ### Part A: Hilbert-Space Riesz Vector Subdifferentials -/

namespace VariationalAnalysis

private lemma tendsto_sum_nhds {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α} {a : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

/-- The translated half-squared norm `y ↦ (1 / 2) * ‖y - y₀‖ ^ 2` on a real inner product space is
`C²` smooth. -/
theorem contDiff_half_norm_sub_sq {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (y₀ : G) :
    ContDiff ℝ 2 (fun y : G ↦ (1 / 2 : ℝ) * ‖y - y₀‖ ^ 2) :=
  contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)

section HilbertSubdiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma toDual_smul_real (c : ℝ) (v : E) :
    InnerProductSpace.toDual ℝ E (c • v) = c • InnerProductSpace.toDual ℝ E v := by
  ext w; simp

/-- The Hilbert-space Fréchet (regular) vector subdifferential of `f : E → ℝ` at `x : E`,
via the Fréchet–Riesz equivalence `InnerProductSpace.toDual ℝ E`. -/
def frechetGrad (f : E → ℝ) (x : E) : Set E :=
  {v | InnerProductSpace.toDual ℝ E v ∈ frechetSubdiff (fun y ↦ (f y : EReal)) x}

theorem frechetGrad_def (f : E → ℝ) (x : E) :
    frechetGrad f x =
      {v | InnerProductSpace.toDual ℝ E v ∈ frechetSubdiff (fun y ↦ (f y : EReal)) x} := rfl

@[simp, grind =]
theorem mem_frechetGrad_iff {f : E → ℝ} {x v : E} :
    v ∈ frechetGrad f x ↔
      InnerProductSpace.toDual ℝ E v ∈ frechetSubdiff (fun y ↦ (f y : EReal)) x := Iff.rfl

/-- The Hilbert-space Mordukhovich (limiting) vector subdifferential of `f : E → ℝ` at `x : E`,
via the Fréchet–Riesz equivalence `InnerProductSpace.toDual ℝ E`. -/
def limitingGrad (f : E → ℝ) (x : E) : Set E :=
  {v | InnerProductSpace.toDual ℝ E v ∈ limitingSubdiff (fun y ↦ (f y : EReal)) x}

theorem limitingGrad_def (f : E → ℝ) (x : E) :
    limitingGrad f x =
      {v | InnerProductSpace.toDual ℝ E v ∈ limitingSubdiff (fun y ↦ (f y : EReal)) x} := rfl

@[simp, grind =]
theorem mem_limitingGrad_iff {f : E → ℝ} {x v : E} :
    v ∈ limitingGrad f x ↔
      InnerProductSpace.toDual ℝ E v ∈ limitingSubdiff (fun y ↦ (f y : EReal)) x := Iff.rfl

/-- Direct inner-product `ε`-characterization of `VariationalAnalysis.frechetGrad`. -/
theorem mem_frechetGrad_iff_eventually {f : E → ℝ} {x v : E} :
    v ∈ frechetGrad f x ↔
      ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x, f x + ⟪v, y - x⟫_ℝ - ε * ‖y - x‖ ≤ f y := by
  rw [mem_frechetGrad_iff, mem_frechetSubdiff_coe_iff]; rfl

/-- Sequential characterization of `VariationalAnalysis.limitingGrad`. -/
theorem mem_limitingGrad_iff_exists_seq {f : E → ℝ} {x v : E} :
    v ∈ limitingGrad f x ↔
      ∃ (u : ℕ → E) (w : ℕ → E),
        (∀ n, w n ∈ frechetGrad f (u n)) ∧ Tendsto u atTop (𝓝 x) ∧
          Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) ∧ Tendsto w atTop (𝓝 v) := by
  rw [mem_limitingGrad_iff, mem_limitingSubdiff_iff]
  simp only [ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top, EReal.toReal_coe,
    true_and]
  constructor
  · rintro ⟨u, η, hmem, hu, hval, hη⟩
    refine ⟨u, fun n ↦ (InnerProductSpace.toDual ℝ E).symm (η n), fun n ↦ ?_, hu, hval, ?_⟩
    · rw [mem_frechetGrad_iff, LinearIsometryEquiv.apply_symm_apply]; exact hmem n
    · simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
        ((InnerProductSpace.toDual ℝ E).symm.continuous.tendsto _).comp hη
  · rintro ⟨u, w, hmem, hu, hval, hw⟩
    exact ⟨u, fun n ↦ InnerProductSpace.toDual ℝ E (w n), hmem, hu, hval,
      ((InnerProductSpace.toDual ℝ E).continuous.tendsto v).comp hw⟩

/-- Every Fréchet vector subgradient of `f` at `x` belongs to `limitingGrad f x`. -/
theorem frechetGrad_subset_limitingGrad (f : E → ℝ) (x : E) :
    frechetGrad f x ⊆ limitingGrad f x :=
  fun _ hv ↦ mem_limitingGrad_iff.2
    (frechetSubdiff_subset_limitingSubdiff _ x (mem_frechetGrad_iff.1 hv))

/-- At every point `x : E`, `limitingGrad f x` is closed in `E`. -/
theorem isClosed_limitingGrad (f : E → ℝ) (x : E) : IsClosed (limitingGrad f x) :=
  (isClosed_limitingSubdiff (fun y ↦ (f y : EReal)) x).preimage
    (InnerProductSpace.toDual ℝ E).continuous

/-- Sequential graph closure of `limitingGrad`: if `w n ∈ limitingGrad f (u n)`, `u n → x`,
`f (u n) → f x`, and `w n → v`, then `v ∈ limitingGrad f x`. -/
theorem mem_limitingGrad_of_tendsto {f : E → ℝ} {x v : E} {u w : ℕ → E}
    (hmem : ∀ n, w n ∈ limitingGrad f (u n)) (hu : Tendsto u atTop (𝓝 x))
    (hval : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x))) (hw : Tendsto w atTop (𝓝 v)) :
    v ∈ limitingGrad f x :=
  mem_limitingGrad_iff.2 (mem_limitingSubdiff_of_tendsto (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
    (fun n ↦ mem_limitingGrad_iff.1 (hmem n)) hu
    (by simpa only [EReal.toReal_coe] using hval)
    (((InnerProductSpace.toDual ℝ E).continuous.tendsto v).comp hw))

/-- Unconstrained Fermat rule for `frechetGrad` at a local minimizer. -/
theorem zero_mem_frechetGrad_of_isLocalMin {f : E → ℝ} {x : E} (hmin : IsLocalMin f x) :
    (0 : E) ∈ frechetGrad f x := by
  rw [mem_frechetGrad_iff, map_zero]
  exact zero_mem_frechetSubdiff_of_isLocalMin (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
    (hmin.mono fun y hy ↦ EReal.coe_le_coe_iff.2 hy)

/-- Unconstrained Fermat rule for `limitingGrad` at a local minimizer. -/
theorem zero_mem_limitingGrad_of_isLocalMin {f : E → ℝ} {x : E} (hmin : IsLocalMin f x) :
    (0 : E) ∈ limitingGrad f x :=
  frechetGrad_subset_limitingGrad f x (zero_mem_frechetGrad_of_isLocalMin hmin)

/-- Smooth right perturbation invariance of `frechetGrad`. -/
theorem mem_frechetGrad_add_iff_of_hasFDerivAt {f g : E → ℝ} {g' x v : E}
    (hg : HasFDerivAt g (InnerProductSpace.toDual ℝ E g') x) :
    v ∈ frechetGrad (fun y ↦ f y + g y) x ↔ v - g' ∈ frechetGrad f x := by
  have hcoe : (fun y ↦ ((f y + g y : ℝ) : EReal)) = fun y ↦ (f y : EReal) + (g y : EReal) := by
    ext y; exact EReal.coe_add (f y) (g y)
  rw [mem_frechetGrad_iff, mem_frechetGrad_iff, hcoe,
    mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hg, map_sub]

/-- Smooth left perturbation invariance of `frechetGrad`. -/
theorem mem_frechetGrad_add_left_iff_of_hasFDerivAt {f g : E → ℝ} {g' x v : E}
    (hg : HasFDerivAt g (InnerProductSpace.toDual ℝ E g') x) :
    v ∈ frechetGrad (fun y ↦ g y + f y) x ↔ v - g' ∈ frechetGrad f x := by
  have hcomm : (fun y ↦ g y + f y) = fun y ↦ f y + g y := by ext y; exact add_comm (g y) (f y)
  rw [hcomm, mem_frechetGrad_add_iff_of_hasFDerivAt hg]

/-- Smooth right perturbation invariance of `limitingGrad`. -/
theorem mem_limitingGrad_add_iff_of_hasFDerivAt {f g : E → ℝ} {g' x v : E}
    (hg : HasFDerivAt g (InnerProductSpace.toDual ℝ E g') x)
    (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y)
    (hcont : ContinuousAt (fderiv ℝ g) x) :
    v ∈ limitingGrad (fun y ↦ f y + g y) x ↔ v - g' ∈ limitingGrad f x := by
  have hcoe : (fun y ↦ ((f y + g y : ℝ) : EReal)) = fun y ↦ (f y : EReal) + (g y : EReal) := by
    ext y; exact EReal.coe_add (f y) (g y)
  rw [mem_limitingGrad_iff, mem_limitingGrad_iff, hcoe,
    mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt hg hdiff hcont, map_sub]

/-- Smooth left perturbation invariance of `limitingGrad`. -/
theorem mem_limitingGrad_add_left_iff_of_hasFDerivAt {f g : E → ℝ} {g' x v : E}
    (hg : HasFDerivAt g (InnerProductSpace.toDual ℝ E g') x)
    (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y)
    (hcont : ContinuousAt (fderiv ℝ g) x) :
    v ∈ limitingGrad (fun y ↦ g y + f y) x ↔ v - g' ∈ limitingGrad f x := by
  have hcomm : (fun y ↦ g y + f y) = fun y ↦ f y + g y := by ext y; exact add_comm (g y) (f y)
  rw [hcomm, mem_limitingGrad_add_iff_of_hasFDerivAt hg hdiff hcont]

/-- Smooth singleton collapse for `frechetGrad` from Fréchet differentiability at `x`. -/
theorem frechetGrad_eq_singleton_of_hasFDerivAt {f : E → ℝ} {g' x : E}
    (hf : HasFDerivAt f (InnerProductSpace.toDual ℝ E g') x) :
    frechetGrad f x = {g'} := by
  ext v
  have hfun : f = fun y ↦ (0 : ℝ) + f y := by ext y; exact (zero_add (f y)).symm
  have hzero : frechetGrad (fun _ : E ↦ (0 : ℝ)) x = {0} := by
    refine Subset.antisymm (fun w hw ↦ ?_)
      (singleton_subset_iff.2 (zero_mem_frechetGrad_of_isLocalMin isLocalMin_const))
    rw [mem_singleton_iff]
    refine ext_inner_right ℝ fun z ↦ ?_
    have hle : ∀ u : E, inner ℝ w u ≤ 0 := fun u ↦ by
      by_cases hu : u = 0
      · simp [hu]
      · have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.eventually_iff.1
          (mem_frechetGrad_iff_eventually.1 hw (δ / ‖u‖) (div_pos hδ hu_pos))
        let t : ℝ := r / (2 * ‖u‖)
        have ht_pos : 0 < t := div_pos hr (by positivity)
        have hmem_ball : x + t • u ∈ Metric.ball x r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht_pos.le]
          calc (r / (2 * ‖u‖)) * ‖u‖ = r / 2 := by field_simp
            _ < r := half_lt_self hr
        have hineq := hball hmem_ball
        rw [add_sub_cancel_left, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg ht_pos.le] at hineq
        have hineq' : t * inner ℝ w u ≤ t * ((δ / ‖u‖) * ‖u‖) := by linarith
        rw [div_mul_cancel₀ δ hu_pos.ne', mul_le_mul_iff_right₀ ht_pos] at hineq'
        linarith
    rw [inner_zero_left]
    exact le_antisymm (hle z) (by have hneg := hle (-z); rw [inner_neg_right] at hneg; linarith)
  rw [hfun, mem_frechetGrad_add_iff_of_hasFDerivAt hf, hzero, mem_singleton_iff,
    mem_singleton_iff, sub_eq_zero]

/-- Smooth singleton collapse for `limitingGrad` for a `C¹` function at `x`. -/
theorem limitingGrad_eq_singleton_of_contDiffAt {f : E → ℝ} {g' x : E}
    (hf_cont : ContDiffAt ℝ 1 f x)
    (hf : HasFDerivAt f (InnerProductSpace.toDual ℝ E g') x) :
    limitingGrad f x = {g'} := by
  ext v
  rw [mem_limitingGrad_iff, limitingSubdiff_coe_eq_singleton_of_contDiffAt hf_cont, hf.fderiv,
    mem_singleton_iff, mem_singleton_iff, (InnerProductSpace.toDual ℝ E).injective.eq_iff]

/-- Smooth singleton collapse for `frechetGrad` under `ContDiffAt ℝ 1 f x` and `HasFDerivAt`. -/
theorem frechetGrad_eq_singleton_of_contDiffAt {f : E → ℝ} {g' x : E}
    (hf_cont : ContDiffAt ℝ 1 f x)
    (hf : HasFDerivAt f (InnerProductSpace.toDual ℝ E g') x) :
    frechetGrad f x = {g'} := by
  refine Subset.antisymm ((frechetGrad_subset_limitingGrad f x).trans_eq
    (limitingGrad_eq_singleton_of_contDiffAt hf_cont hf)) ?_
  rw [frechetGrad_eq_singleton_of_hasFDerivAt hf]

@[simp]
theorem frechetGrad_const (c : ℝ) (x : E) : frechetGrad (fun _ ↦ c) x = {0} :=
  frechetGrad_eq_singleton_of_hasFDerivAt (by simpa only [map_zero] using hasFDerivAt_const c x)

@[simp]
theorem limitingGrad_const (c : ℝ) (x : E) : limitingGrad (fun _ ↦ c) x = {0} :=
  limitingGrad_eq_singleton_of_contDiffAt contDiffAt_const
    (by simpa only [map_zero] using hasFDerivAt_const c x)

private lemma smul_mem_frechetGrad_const_mul {c : ℝ} (hc : 0 < c) {f : E → ℝ} {x v : E}
    (hv : v ∈ frechetGrad f x) : c • v ∈ frechetGrad (fun y ↦ c * f y) x := by
  rw [mem_frechetGrad_iff_eventually] at hv ⊢
  intro ε hε
  filter_upwards [hv (ε / c) (div_pos hε hc)] with y hy
  rw [real_inner_smul_left]
  have hmul := mul_le_mul_of_nonneg_left hy hc.le
  have hcancel : c * ((ε / c) * ‖y - x‖) = ε * ‖y - x‖ := by field_simp [hc.ne']
  linarith

/-- Positive scalar homogeneity of `frechetGrad` for `0 < τ`. -/
theorem mem_frechetGrad_const_mul_iff {τ : ℝ} (hτ : 0 < τ) {f : E → ℝ} {x w : E} :
    w ∈ frechetGrad (fun y ↦ τ * f y) x ↔ τ⁻¹ • w ∈ frechetGrad f x := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · have h := smul_mem_frechetGrad_const_mul (inv_pos.2 hτ) hw
    have hfun : (fun y ↦ τ⁻¹ * (τ * f y)) = f := by ext y; exact inv_mul_cancel_left₀ hτ.ne' (f y)
    rwa [hfun] at h
  · have h := smul_mem_frechetGrad_const_mul hτ hw
    rwa [smul_inv_smul₀ hτ.ne'] at h

/-- Positive scalar homogeneity of `limitingGrad` for `0 < τ`. -/
theorem mem_limitingGrad_const_mul_iff {τ : ℝ} (hτ : 0 < τ) {f : E → ℝ} {x w : E} :
    w ∈ limitingGrad (fun y ↦ τ * f y) x ↔ τ⁻¹ • w ∈ limitingGrad f x := by
  rw [mem_limitingGrad_iff_exists_seq, mem_limitingGrad_iff_exists_seq]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, z, hz, hu, hval, hlim⟩
    refine ⟨u, fun n ↦ τ⁻¹ • z n, fun n ↦ (mem_frechetGrad_const_mul_iff hτ).1 (hz n), hu, ?_,
      hlim.const_smul τ⁻¹⟩
    simpa only [inv_mul_cancel_left₀ hτ.ne'] using hval.const_mul τ⁻¹
  · rintro ⟨u, z, hz, hu, hval, hlim⟩
    refine ⟨u, fun n ↦ τ • z n, fun n ↦ ?_, hu, hval.const_mul τ, ?_⟩
    · rw [mem_frechetGrad_const_mul_iff hτ, inv_smul_smul₀ hτ.ne']; exact hz n
    · simpa only [smul_inv_smul₀ hτ.ne'] using hlim.const_smul τ

/-- The translated half-squared norm `y ↦ (1 / 2) * ‖y - y₀‖ ^ 2` has Fréchet derivative
`InnerProductSpace.toDual ℝ E (x - y₀)` at `x`. -/
theorem hasFDerivAt_half_norm_sub_sq (y₀ x : E) :
    HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ‖y - y₀‖ ^ 2)
      (InnerProductSpace.toDual ℝ E (x - y₀)) x := by
  have hp : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ‖y - y₀‖ ^ 2)
      ((1 / 2 : ℝ) • (2 • (innerSL ℝ (x - y₀)).comp (ContinuousLinearMap.id ℝ E))) x :=
    (((hasFDerivAt_id x).sub_const y₀).norm_sq).const_mul (1 / 2 : ℝ)
  refine hp.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    smul_eq_mul]
  ring

/-- Quadratic proximal Fermat rule for `frechetGrad`: if `x` locally minimizes
`y ↦ (1 / 2) * ‖y - y₀‖ ^ 2 + τ * f y`, then `y₀ - x ∈ frechetGrad (fun y ↦ τ * f y) x`. -/
theorem sub_mem_frechetGrad_const_mul_of_isLocalMin {f : E → ℝ} {y₀ x : E} {τ : ℝ}
    (hmin : IsLocalMin (fun y ↦ (1 / 2 : ℝ) * ‖y - y₀‖ ^ 2 + τ * f y) x) :
    y₀ - x ∈ frechetGrad (fun y ↦ τ * f y) x := by
  have h0 := (mem_frechetGrad_add_left_iff_of_hasFDerivAt (hasFDerivAt_half_norm_sub_sq y₀ x)).1
    (zero_mem_frechetGrad_of_isLocalMin hmin)
  rwa [zero_sub, neg_sub] at h0

/-- Quadratic proximal Fermat rule for `limitingGrad`. -/
theorem sub_mem_limitingGrad_const_mul_of_isLocalMin {f : E → ℝ} {y₀ x : E} {τ : ℝ}
    (hmin : IsLocalMin (fun y ↦ (1 / 2 : ℝ) * ‖y - y₀‖ ^ 2 + τ * f y) x) :
    y₀ - x ∈ limitingGrad (fun y ↦ τ * f y) x :=
  frechetGrad_subset_limitingGrad _ x (sub_mem_frechetGrad_const_mul_of_isLocalMin hmin)

/-- Rescaled quadratic proximal Fermat rule for `frechetGrad` when `0 < τ`. -/
theorem inv_smul_sub_mem_frechetGrad_of_isLocalMin {f : E → ℝ} {y₀ x : E} {τ : ℝ}
    (hτ : 0 < τ) (hmin : IsLocalMin (fun y ↦ (1 / 2 : ℝ) * ‖y - y₀‖ ^ 2 + τ * f y) x) :
    τ⁻¹ • (y₀ - x) ∈ frechetGrad f x :=
  (mem_frechetGrad_const_mul_iff hτ).1 (sub_mem_frechetGrad_const_mul_of_isLocalMin hmin)

/-- Rescaled quadratic proximal Fermat rule for `limitingGrad` when `0 < τ`. -/
theorem inv_smul_sub_mem_limitingGrad_of_isLocalMin {f : E → ℝ} {y₀ x : E} {τ : ℝ}
    (hτ : 0 < τ) (hmin : IsLocalMin (fun y ↦ (1 / 2 : ℝ) * ‖y - y₀‖ ^ 2 + τ * f y) x) :
    τ⁻¹ • (y₀ - x) ∈ limitingGrad f x :=
  frechetGrad_subset_limitingGrad f x (inv_smul_sub_mem_frechetGrad_of_isLocalMin hτ hmin)

/-- Exact pullback of `frechetGrad` under a linear isometric equivalence `e : E ≃ₗᵢ[ℝ] F`. -/
theorem mem_frechetGrad_comp_linearIsometryEquiv {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : F → ℝ} (e : E ≃ₗᵢ[ℝ] F) {x v : E} :
    v ∈ frechetGrad (f ∘ e) x ↔ e v ∈ frechetGrad f (e x) := by
  have hdual : InnerProductSpace.toDual ℝ E v =
      (InnerProductSpace.toDual ℝ F (e v)).comp (e.toContinuousLinearEquiv : E →L[ℝ] F) := by
    ext w; change inner ℝ v w = inner ℝ (e v) (e w); exact (e.inner_map_map v w).symm
  have hcomp : (fun y : E ↦ ((f ∘ e) y : EReal)) = (fun z : F ↦ (f z : EReal)) ∘ e := rfl
  rw [mem_frechetGrad_iff, mem_frechetGrad_iff, hdual, hcomp]
  exact mem_frechetSubdiff_comp_continuousLinearEquiv (φ := fun z ↦ (f z : EReal))
    e.toContinuousLinearEquiv

/-- Exact pullback of `limitingGrad` under a linear isometric equivalence `e : E ≃ₗᵢ[ℝ] F`. -/
theorem mem_limitingGrad_comp_linearIsometryEquiv {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : F → ℝ} (e : E ≃ₗᵢ[ℝ] F) {x v : E} :
    v ∈ limitingGrad (f ∘ e) x ↔ e v ∈ limitingGrad f (e x) := by
  have hdual : InnerProductSpace.toDual ℝ E v =
      (InnerProductSpace.toDual ℝ F (e v)).comp (e.toContinuousLinearEquiv : E →L[ℝ] F) := by
    ext w; change inner ℝ v w = inner ℝ (e v) (e w); exact (e.inner_map_map v w).symm
  have hcomp : (fun y : E ↦ ((f ∘ e) y : EReal)) = (fun z : F ↦ (f z : EReal)) ∘ e := rfl
  rw [mem_limitingGrad_iff, mem_limitingGrad_iff, hdual, hcomp]
  exact mem_limitingSubdiff_comp_continuousLinearEquiv (φ := fun z ↦ (f z : EReal))
    e.toContinuousLinearEquiv

/-- Global Lipschitz bound on Fréchet subgradients: `‖v‖ ≤ K`. -/
theorem norm_le_of_mem_frechetGrad_of_lipschitzWith {f : E → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) {x v : E} (hv : v ∈ frechetGrad f x) :
    ‖v‖ ≤ K := by
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.eventually_iff.1
      (mem_frechetGrad_iff_eventually.1 hv ε hε)
    let t : ℝ := δ / (2 * ‖v‖)
    have ht_pos : 0 < t := div_pos hδ (by positivity)
    have htv_norm : ‖t • v‖ = δ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]; dsimp [t]; field_simp
    have hmem : x + t • v ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, htv_norm]; exact half_lt_self hδ
    have hsub := hball hmem
    have hdiff : x + t • v - x = t • v := add_sub_cancel_left x (t • v)
    rw [hdiff, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hsub
    have hlip : f (x + t • v) - f x ≤ (K : ℝ) * (t * ‖v‖) := by
      have hd := hf.dist_le_mul (x + t • v) x
      rw [Real.dist_eq, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le] at hd
      exact (le_abs_self _).trans hd
    have hprod : (t * ‖v‖) * ‖v‖ ≤ (t * ‖v‖) * ((K : ℝ) + ε) := by nlinarith
    exact (mul_le_mul_iff_right₀ (mul_pos ht_pos hv_pos)).1 hprod

/-- Global Lipschitz bound on Mordukhovich limiting subgradients: `‖v‖ ≤ K`. -/
theorem norm_le_of_mem_limitingGrad_of_lipschitzWith {f : E → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) {x v : E} (hv : v ∈ limitingGrad f x) :
    ‖v‖ ≤ K := by
  obtain ⟨u, w, hmem, _, _, hw⟩ := mem_limitingGrad_iff_exists_seq.1 hv
  exact le_of_tendsto' ((continuous_norm.tendsto v).comp hw)
    fun n ↦ norm_le_of_mem_frechetGrad_of_lipschitzWith hf (hmem n)

/-- **Universal nonemptiness of `limitingGrad` for Lipschitz functions in finite dimensions**:
on a finite-dimensional real Hilbert space `E`, every globally `K`-Lipschitz function `f : E → ℝ`
has nonempty Mordukhovich limiting subdifferential at every point `x : E`. -/
theorem nonempty_limitingGrad_of_lipschitzWith [FiniteDimensional ℝ E] {f : E → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) (x : E) :
    (limitingGrad f x).Nonempty := by
  let R : ℝ := (K : ℝ) + 1
  have hR_nonneg : 0 ≤ R := by positivity
  have hcomp_B : IsCompact (Metric.closedBall x R) := isCompact_closedBall x R
  have hne_B : (Metric.closedBall x R).Nonempty := ⟨x, Metric.mem_closedBall_self hR_nonneg⟩
  let φ : ℕ → E → ℝ := fun m z ↦ f z + ((m : ℝ) + 1) * ‖z - x‖ ^ 2
  have hex : ∀ m : ℕ, ∃ u ∈ Metric.closedBall x R, IsMinOn (φ m) (Metric.closedBall x R) u :=
    fun m ↦ hcomp_B.exists_isMinOn hne_B
      (hf.continuous.add (continuous_const.mul
        ((continuous_id.sub continuous_const).norm.pow 2))).continuousOn
  choose u _ hu_min using hex
  have hglob : ∀ (m : ℕ) (z : E), φ m (u m) ≤ φ m z := by
    intro m z
    have hux : φ m (u m) ≤ f x := by
      simpa [φ] using hu_min m (Metric.mem_closedBall_self hR_nonneg)
    by_cases hz : z ∈ Metric.closedBall x R
    · exact hu_min m hz
    · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hz
      have hlip : f x - f z ≤ (K : ℝ) * ‖z - x‖ := by
        have hd := hf.dist_le_mul x z
        rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at hd
        exact (le_abs_self _).trans hd
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
      have hsq : ‖z - x‖ ^ 2 ≤ ((m : ℝ) + 1) * ‖z - x‖ ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hm1
      have hnorm_pos : 0 < ‖z - x‖ := lt_of_le_of_lt hR_nonneg hz
      have hcoercive : f x < φ m z := by dsimp [φ, R] at hz ⊢; nlinarith
      exact hux.trans hcoercive.le
  have hnorm_u : ∀ m : ℕ, ‖u m - x‖ ≤ (K : ℝ) / ((m : ℝ) + 1) := by
    intro m
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    by_cases h0 : ‖u m - x‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖u m - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hle_fx : φ m (u m) ≤ f x := by simpa [φ] using hglob m x
      have hlip : f x - f (u m) ≤ (K : ℝ) * ‖u m - x‖ := by
        have hd := hf.dist_le_mul x (u m)
        rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at hd
        exact (le_abs_self _).trans hd
      have hsq : (((m : ℝ) + 1) * ‖u m - x‖) * ‖u m - x‖ ≤ (K : ℝ) * ‖u m - x‖ := by
        dsimp [φ] at hle_fx; nlinarith
      exact (le_div_iff₀ hm_pos).2 (by rw [mul_comm]; exact (mul_le_mul_iff_left₀ hpos).1 hsq)
  have hu_tendsto : Tendsto u atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun m : ℕ ↦ (K : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_u hzero
  let w : ℕ → E := fun m ↦ -((2 * ((m : ℝ) + 1)) • (u m - x))
  have hw_mem : ∀ m : ℕ, w m ∈ frechetGrad f (u m) := fun m ↦ by
    have hquad_eq : (fun z : E ↦ ((m : ℝ) + 1) * ‖z - x‖ ^ 2) =
        fun z : E ↦ (2 * ((m : ℝ) + 1)) * ((1 / 2 : ℝ) * ‖z - x‖ ^ 2) := by ext z; ring
    have hfderiv : HasFDerivAt (fun z : E ↦ ((m : ℝ) + 1) * ‖z - x‖ ^ 2)
        (InnerProductSpace.toDual ℝ E ((2 * ((m : ℝ) + 1)) • (u m - x))) (u m) := by
      rw [hquad_eq, toDual_smul_real]
      exact (hasFDerivAt_half_norm_sub_sq x (u m)).const_mul (2 * ((m : ℝ) + 1))
    simpa [w] using (mem_frechetGrad_add_iff_of_hasFDerivAt hfderiv).1
      (zero_mem_frechetGrad_of_isLocalMin (Eventually.of_forall (hglob m)))
  have hw_ball : ∀ m : ℕ, w m ∈ Metric.closedBall (0 : E) K := fun m ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_of_mem_frechetGrad_of_lipschitzWith hf (hw_mem m)
  obtain ⟨v, _, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_closedBall (0 : E) K).tendsto_subseq hw_ball
  exact ⟨v, mem_limitingGrad_iff_exists_seq.2
    ⟨u ∘ ψ, w ∘ ψ, fun n ↦ hw_mem (ψ n), hu_tendsto.comp hψ_mono.tendsto_atTop,
      (hf.continuous.tendsto x).comp (hu_tendsto.comp hψ_mono.tendsto_atTop), hψ_lim⟩⟩

end HilbertSubdiff

section PiLpSumRule

private lemma norm_apply_le_piLp_two {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] (z : PiLp 2 F) (i : ι) : ‖z i‖ ≤ ‖z‖ := by
  have hsq : ‖z i‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖z j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (z i), norm_nonneg z]

private lemma tendsto_piLp_two_of_forall {ι : Type*} [Finite ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] {u : ℕ → PiLp 2 F} {x : PiLp 2 F}
    (h : ∀ i : ι, Tendsto (fun n ↦ u n i) atTop (𝓝 (x i))) :
    Tendsto u atTop (𝓝 x) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n ↦ ‖u n - x‖ ^ 2) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n ↦ ∑ i : ι, ‖u n i - x i‖ ^ 2) atTop (𝓝 (∑ _i : ι, (0 : ℝ) ^ 2)) :=
      tendsto_sum_nhds Finset.univ fun i _ ↦ (tendsto_iff_norm_sub_tendsto_zero.1 (h i)).pow 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
      at hsum
    exact hsum.congr fun n ↦ (PiLp.norm_sq_eq_of_L2 F (u n - x)).symm
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg (u n - x))

variable {ι : Type*} [Fintype ι] {F : ι → Type*}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)] [∀ i, CompleteSpace (F i)]

/-- Exact coordinatewise separable sum rule for `frechetGrad` on `PiLp 2 F`. -/
theorem mem_frechetGrad_sum_piLp_iff {f : ∀ i, F i → ℝ} {x v : PiLp 2 F} :
    v ∈ frechetGrad (fun y : PiLp 2 F ↦ ∑ i : ι, f i (y i)) x ↔
      ∀ i : ι, v i ∈ frechetGrad (f i) (x i) := by
  constructor
  · intro hv i
    classical
    rw [mem_frechetGrad_iff_eventually] at hv ⊢
    intro ε hε
    let g : F i → PiLp 2 F := fun z ↦ WithLp.toLp 2 (Function.update x.ofLp i z)
    have hnorm_g : ∀ z₁ z₂ : F i, ‖g z₁ - g z₂‖ = ‖z₁ - z₂‖ := fun z₁ z₂ ↦ by
      have hsq : ‖g z₁ - g z₂‖ ^ 2 = ‖z₁ - z₂‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
          (fun hi ↦ False.elim (hi (Finset.mem_univ i)))).trans ?_
        · change ‖Function.update x.ofLp i z₁ j - Function.update x.ofLp i z₂ j‖ ^ 2 = 0
          rw [Function.update_of_ne hji, Function.update_of_ne hji, sub_self, norm_zero, sq]; ring
        · change ‖Function.update x.ofLp i z₁ i - Function.update x.ofLp i z₂ i‖ ^ 2 = _
          rw [Function.update_self, Function.update_self]
      nlinarith [norm_nonneg (g z₁ - g z₂), norm_nonneg (z₁ - z₂)]
    have hgx : g (x i) = x := by
      ext j; change Function.update x.ofLp i (x i) j = x j
      rcases eq_or_ne j i with rfl | hji
      · exact Function.update_self j (x j) x.ofLp
      · exact Function.update_of_ne hji (x i) x.ofLp
    have hnorm_zx : ∀ z : F i, ‖g z - x‖ = ‖z - x i‖ := fun z ↦ by
      have hsub_eq : g z - x = g z - g (x i) := congrArg (g z - ·) hgx.symm
      rw [hsub_eq, hnorm_g z (x i)]
    have htendsto_g : Tendsto g (𝓝 (x i)) (𝓝 x) := Metric.tendsto_nhds_nhds.2 fun δ hδ ↦
      ⟨δ, hδ, fun {z} hz ↦ by
        rw [dist_eq_norm, hnorm_zx z]
        simpa [dist_eq_norm] using hz⟩
    filter_upwards [htendsto_g.eventually (hv ε hε)] with z hz
    have hinner : inner ℝ v (g z - x) = inner ℝ (v i) (z - x i) := by
      rw [PiLp.inner_apply]
      refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
        (fun hi ↦ False.elim (hi (Finset.mem_univ i)))).trans ?_
      · change inner ℝ (v j) (Function.update x.ofLp i z j - x j) = 0
        rw [Function.update_of_ne hji, sub_self, inner_zero_right]
      · change inner ℝ (v i) (Function.update x.ofLp i z i - x i) = _; rw [Function.update_self]
    have hsum : ∑ j : ι, f j ((g z) j) - ∑ j : ι, f j (x j) = f i z - f i (x i) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
        (fun hi ↦ False.elim (hi (Finset.mem_univ i)))).trans ?_
      · change f j (Function.update x.ofLp i z j) - f j (x j) = 0
        rw [Function.update_of_ne hji, sub_self]
      · change f i (Function.update x.ofLp i z i) - f i (x i) = _; rw [Function.update_self]
    rw [hinner, hnorm_zx z] at hz; linarith
  · intro hv
    rw [mem_frechetGrad_iff_eventually]
    intro ε hε
    by_cases hne : (Finset.univ : Finset ι).Nonempty
    · have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hne)
      have hε' : 0 < ε / (Fintype.card ι : ℝ) := div_pos hε hcard
      have hfi : ∀ i ∈ (Finset.univ : Finset ι),
          ∀ᶠ y : PiLp 2 F in 𝓝 x,
            f i (x i) + inner ℝ (v i) (y i - x i) -
              (ε / (Fintype.card ι : ℝ)) * ‖y i - x i‖ ≤ f i (y i) := fun i _ ↦
        ((PiLp.continuous_apply 2 F i).continuousAt (x := x)).eventually
          (mem_frechetGrad_iff_eventually.1 (hv i) _ hε')
      filter_upwards [(Filter.eventually_all_finset Finset.univ).2 hfi] with y hy
      have hsum_le := Finset.sum_le_sum hy
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_le
      have herr : ∑ i : ι, (ε / (Fintype.card ι : ℝ)) * ‖y i - x i‖ ≤ ε * ‖y - x‖ := by
        calc ∑ i : ι, (ε / (Fintype.card ι : ℝ)) * ‖y i - x i‖
            ≤ ∑ _i : ι, (ε / (Fintype.card ι : ℝ)) * ‖y - x‖ :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left (norm_apply_le_piLp_two (y - x) i) hε'.le
          _ = (Fintype.card ι : ℝ) * ((ε / (Fintype.card ι : ℝ)) * ‖y - x‖) := by
              simp [nsmul_eq_mul]
          _ = ε * ‖y - x‖ := by field_simp [hcard.ne']
      have hinner : inner ℝ v (y - x) = ∑ i : ι, inner ℝ (v i) (y i - x i) :=
        PiLp.inner_apply v (y - x)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine Eventually.of_forall fun y ↦ ?_
      rw [PiLp.inner_apply, hne]
      simp only [Finset.sum_empty, add_zero, zero_sub]
      linarith [mul_nonneg hε.le (norm_nonneg (y - x))]

/-- Exact coordinatewise separable sum rule for `limitingGrad` on `PiLp 2 F` when each summand
`f i` is continuous at `x i`. -/
theorem mem_limitingGrad_sum_piLp_iff_of_continuousAt {f : ∀ i, F i → ℝ} {x v : PiLp 2 F}
    (hcont : ∀ i : ι, ContinuousAt (f i) (x i)) :
    v ∈ limitingGrad (fun y : PiLp 2 F ↦ ∑ i : ι, f i (y i)) x ↔
      ∀ i : ι, v i ∈ limitingGrad (f i) (x i) := by
  constructor
  · intro hv i
    obtain ⟨u, w, hmem, hu, _, hw⟩ := mem_limitingGrad_iff_exists_seq.1 hv
    have hui : Tendsto (fun n ↦ u n i) atTop (𝓝 (x i)) :=
      ((PiLp.continuous_apply 2 F i).tendsto x).comp hu
    have hwi : Tendsto (fun n ↦ w n i) atTop (𝓝 (v i)) :=
      ((PiLp.continuous_apply 2 F i).tendsto v).comp hw
    exact mem_limitingGrad_iff_exists_seq.2
      ⟨fun n ↦ u n i, fun n ↦ w n i, fun n ↦ mem_frechetGrad_sum_piLp_iff.1 (hmem n) i,
        hui, (hcont i).tendsto.comp hui, hwi⟩
  · intro hv
    have hex : ∀ i : ι, ∃ (u : ℕ → F i) (w : ℕ → F i),
        (∀ n, w n ∈ frechetGrad (f i) (u n)) ∧ Tendsto u atTop (𝓝 (x i)) ∧
          Tendsto (fun n ↦ f i (u n)) atTop (𝓝 (f i (x i))) ∧ Tendsto w atTop (𝓝 (v i)) :=
      fun i ↦ mem_limitingGrad_iff_exists_seq.1 (hv i)
    choose u w hmem hu hval hw using hex
    exact mem_limitingGrad_iff_exists_seq.2
      ⟨fun n ↦ WithLp.toLp 2 (fun i ↦ u i n), fun n ↦ WithLp.toLp 2 (fun i ↦ w i n),
       fun n ↦ mem_frechetGrad_sum_piLp_iff.2 fun i ↦ hmem i n,
       tendsto_piLp_two_of_forall hu,
       tendsto_sum_nhds Finset.univ fun i _ ↦ hval i,
       tendsto_piLp_two_of_forall hw⟩

end PiLpSumRule

end VariationalAnalysis

/-! ### Part B: Scalar Log-Sum Proximal Calculus -/

namespace TubalTensor

/-- The scalar log-sum proximal objective
`g_{τ, ε, y}(x) = (1 / 2) * (x - y) ^ 2 + τ * log (x + ε)`. -/
def logProxScalarObj (τ ε y x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x - y) ^ 2 + τ * Real.log (x + ε)

theorem logProxScalarObj_def (τ ε y x : ℝ) :
    logProxScalarObj τ ε y x = (1 / 2 : ℝ) * (x - y) ^ 2 + τ * Real.log (x + ε) := rfl

/-- The symmetric extension `F_{τ, ε, y}(x) = (1 / 2) * (x - y) ^ 2 + τ * log (|x| + ε)`. -/
def logProxSymmObj (τ ε y x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x - y) ^ 2 + τ * Real.log (|x| + ε)

theorem logProxSymmObj_def (τ ε y x : ℝ) :
    logProxSymmObj τ ε y x = (1 / 2 : ℝ) * (x - y) ^ 2 + τ * Real.log (|x| + ε) := rfl

/-- The linear stationary coefficient `c₁(y, ε) = y - ε`. -/
def logProxC1 (y ε : ℝ) : ℝ := y - ε

theorem logProxC1_def (y ε : ℝ) : logProxC1 y ε = y - ε := rfl

/-- The quadratic discriminant `c₂(τ, ε, y) = (y - ε) ^ 2 - 4 * (τ - ε * y)`. -/
def logProxDiscrim (τ ε y : ℝ) : ℝ := (y - ε) ^ 2 - 4 * (τ - ε * y)

theorem logProxDiscrim_def (τ ε y : ℝ) :
    logProxDiscrim τ ε y = (y - ε) ^ 2 - 4 * (τ - ε * y) := rfl

/-- Algebraic identity rewriting `logProxDiscrim τ ε y` as `(y + ε) ^ 2 - 4 * τ`. -/
theorem logProxDiscrim_eq_sq_sub (τ ε y : ℝ) :
    logProxDiscrim τ ε y = (y + ε) ^ 2 - 4 * τ := by rw [logProxDiscrim_def]; ring

/-- The upper quadratic stationary root `(c₁(y, ε) + √(c₂(τ, ε, y))) / 2`. -/
def logProxRoot (τ ε y : ℝ) : ℝ :=
  (logProxC1 y ε + Real.sqrt (logProxDiscrim τ ε y)) / 2

theorem logProxRoot_def (τ ε y : ℝ) :
    logProxRoot τ ε y = (logProxC1 y ε + Real.sqrt (logProxDiscrim τ ε y)) / 2 := rfl

/-- The Xie et al. (2016) stationary thresholding map `T^{stat}_{τ, ε}(y)`. -/
def logStatThresh (τ ε y : ℝ) : ℝ :=
  if logProxDiscrim τ ε y ≤ 0 then 0 else logProxRoot τ ε y

theorem logStatThresh_def (τ ε y : ℝ) :
    logStatThresh τ ε y = if logProxDiscrim τ ε y ≤ 0 then 0 else logProxRoot τ ε y := rfl

/-- The Gong et al. (2013) global-comparison proximal map `T^{prox}_{τ, ε}(y)`. -/
def logGlobalProx (τ ε y : ℝ) : ℝ :=
  if 0 < logProxDiscrim τ ε y ∧ 0 < logProxRoot τ ε y ∧
      logProxScalarObj τ ε y (logProxRoot τ ε y) ≤ logProxScalarObj τ ε y 0
    then logProxRoot τ ε y else 0

theorem logGlobalProx_def (τ ε y : ℝ) :
    logGlobalProx τ ε y =
      if 0 < logProxDiscrim τ ε y ∧ 0 < logProxRoot τ ε y ∧
          logProxScalarObj τ ε y (logProxRoot τ ε y) ≤ logProxScalarObj τ ε y 0
        then logProxRoot τ ε y else 0 := rfl

/-! #### Private Calculus Helpers for `logProxScalarObj` and `logProxSymmObj` -/

private def logProxQuad (τ ε y x : ℝ) : ℝ := x ^ 2 - logProxC1 y ε * x + (τ - ε * y)

private def logProxLowerRoot (τ ε y : ℝ) : ℝ :=
  (logProxC1 y ε - Real.sqrt (logProxDiscrim τ ε y)) / 2

private lemma logProxQuad_complete_sq (τ ε y x : ℝ) :
    logProxQuad τ ε y x = (x - logProxC1 y ε / 2) ^ 2 - logProxDiscrim τ ε y / 4 := by
  dsimp [logProxQuad, logProxC1, logProxDiscrim]; ring

private lemma logProxQuad_factor {τ ε y : ℝ} (hΔ : 0 ≤ logProxDiscrim τ ε y) (x : ℝ) :
    logProxQuad τ ε y x = (x - logProxLowerRoot τ ε y) * (x - logProxRoot τ ε y) := by
  calc logProxQuad τ ε y x
      = (x - logProxC1 y ε / 2) ^ 2 - Real.sqrt (logProxDiscrim τ ε y) ^ 2 / 4 := by
          rw [Real.sq_sqrt hΔ, logProxQuad_complete_sq]
    _ = (x - logProxLowerRoot τ ε y) * (x - logProxRoot τ ε y) := by
          dsimp [logProxLowerRoot, logProxRoot]; ring

private lemma logProxLowerRoot_mul_logProxRoot {τ ε y : ℝ} (hΔ : 0 ≤ logProxDiscrim τ ε y) :
    logProxLowerRoot τ ε y * logProxRoot τ ε y = τ - ε * y := by
  have h := logProxQuad_factor hΔ 0; dsimp [logProxQuad] at h; linarith

private lemma hasDerivAt_half_sub_sq (y x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - y) ^ 2) (x - y) x := by
  have hp : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ((t - y) * (t - y)))
      ((1 / 2 : ℝ) * ((1 : ℝ) * (x - y) + (x - y) * 1)) x :=
    (((hasDerivAt_id x).sub_const y).mul ((hasDerivAt_id x).sub_const y)).const_mul (1 / 2 : ℝ)
  have hfun : (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - y) ^ 2) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * ((t - y) * (t - y)) := by ext t; ring
  rw [hfun]
  exact hp.congr_deriv (by ring)

private lemma hasDerivAt_logProxScalarObj {τ ε y x : ℝ} (hxε : x + ε ≠ 0) :
    HasDerivAt (logProxScalarObj τ ε y) (logProxQuad τ ε y x / (x + ε)) x := by
  have h1 := hasDerivAt_half_sub_sq y x
  have h2 : HasDerivAt (fun t : ℝ ↦ τ * Real.log (t + ε)) (τ * ((1 : ℝ) / (x + ε))) x :=
    (((hasDerivAt_id x).add_const ε).log hxε).const_mul τ
  have hfun : logProxScalarObj τ ε y =
      fun t : ℝ ↦ (1 / 2 : ℝ) * (t - y) ^ 2 + τ * Real.log (t + ε) := rfl
  rw [hfun]
  refine (h1.add h2).congr_deriv ?_
  change (x - y) + τ * (1 / (x + ε)) = (x ^ 2 - (y - ε) * x + (τ - ε * y)) / (x + ε)
  field_simp [hxε]; ring

private lemma continuousOn_logProxScalarObj {τ ε y : ℝ} (hε : 0 < ε) :
    ContinuousOn (logProxScalarObj τ ε y) (Set.Ici 0) := fun x hx ↦
  (hasDerivAt_logProxScalarObj (by linarith [Set.mem_Ici.1 hx])).continuousAt.continuousWithinAt

private lemma strictMonoOn_logProxScalarObj_of_discrim_nonpos {τ ε y : ℝ}
    (hε : 0 < ε) (hΔ : logProxDiscrim τ ε y ≤ 0) :
    StrictMonoOn (logProxScalarObj τ ε y) (Set.Ici 0) := by
  have hmono : MonotoneOn (logProxScalarObj τ ε y) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuousOn_logProxScalarObj hε)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Ici] at hx
      exact (hasDerivAt_logProxScalarObj (by linarith [Set.mem_Ioi.1 hx])).differentiableAt
        |>.differentiableWithinAt
    · rw [interior_Ici] at hx
      have hx_pos : 0 < x + ε := by linarith [Set.mem_Ioi.1 hx]
      rw [(hasDerivAt_logProxScalarObj hx_pos.ne').deriv, logProxQuad_complete_sq]
      exact div_nonneg (by nlinarith [sq_nonneg (x - logProxC1 y ε / 2)]) hx_pos.le
  intro a ha b hb hab
  let c : ℝ := logProxC1 y ε / 2
  let m : ℝ := (a + b) / 2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have hm0 : 0 ≤ m := by dsimp [m]; linarith [Set.mem_Ici.1 ha]
  by_cases hcm : c ≤ m
  · have hstrict : StrictMonoOn (logProxScalarObj τ ε y) (Set.Icc m b) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc m b)
        ((continuousOn_logProxScalarObj hε).mono
          (Set.Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hm0))) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hx_pos : 0 < x + ε := by linarith [hx.1]
      rw [(hasDerivAt_logProxScalarObj hx_pos.ne').deriv, logProxQuad_complete_sq]
      have hxc : 0 < x - logProxC1 y ε / 2 := by dsimp [c] at hcm; linarith [hx.1]
      exact div_pos (by linarith [sq_pos_of_pos hxc]) hx_pos
    exact (hmono ha hm0 ham.le).trans_lt
      (hstrict (left_mem_Icc.2 hmb.le) (right_mem_Icc.2 hmb.le) hmb)
  · push Not at hcm
    have hstrict : StrictMonoOn (logProxScalarObj τ ε y) (Set.Icc a m) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc a m)
        ((continuousOn_logProxScalarObj hε).mono
          (Set.Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ha))) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hx_pos : 0 < x + ε := by linarith [Set.mem_Ici.1 ha, hx.1]
      rw [(hasDerivAt_logProxScalarObj hx_pos.ne').deriv, logProxQuad_complete_sq]
      have hcx : 0 < logProxC1 y ε / 2 - x := by dsimp [c] at hcm; linarith [hx.2]
      have hsq : 0 < (x - logProxC1 y ε / 2) ^ 2 := by nlinarith [sq_pos_of_pos hcx]
      exact div_pos (by linarith) hx_pos
    exact (hstrict (left_mem_Icc.2 ham.le) (right_mem_Icc.2 ham.le) ham).trans_le
      (hmono hm0 hb hmb.le)

private lemma strictMonoOn_logProxScalarObj_Iic_lowerRoot {τ ε y : ℝ}
    (hε : 0 < ε) (hΔ : 0 < logProxDiscrim τ ε y) :
    StrictMonoOn (logProxScalarObj τ ε y) (Set.Icc 0 (logProxLowerRoot τ ε y)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 _)
    ((continuousOn_logProxScalarObj hε).mono Set.Icc_subset_Ici_self) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hx_pos : 0 < x + ε := by linarith [hx.1]
  have hlt_roots : logProxLowerRoot τ ε y < logProxRoot τ ε y := by
    dsimp [logProxLowerRoot, logProxRoot]; linarith [Real.sqrt_pos.2 hΔ]
  rw [(hasDerivAt_logProxScalarObj hx_pos.ne').deriv, logProxQuad_factor hΔ.le]
  exact div_pos (mul_pos_of_neg_of_neg (sub_neg.2 hx.2) (sub_neg.2 (hx.2.trans hlt_roots))) hx_pos

private lemma strictAntiOn_logProxScalarObj_between_roots {τ ε y : ℝ}
    (hε : 0 < ε) (hΔ : 0 < logProxDiscrim τ ε y) :
    StrictAntiOn (logProxScalarObj τ ε y)
      (Set.Icc (max 0 (logProxLowerRoot τ ε y)) (logProxRoot τ ε y)) := by
  have ha0 : 0 ≤ max 0 (logProxLowerRoot τ ε y) := le_max_left _ _
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    ((continuousOn_logProxScalarObj hε).mono
      (Set.Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ha0))) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hx_pos : 0 < x + ε := by linarith [ha0, hx.1]
  rw [(hasDerivAt_logProxScalarObj hx_pos.ne').deriv, logProxQuad_factor hΔ.le]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (sub_pos.2 ((le_max_right 0 _).trans_lt hx.1)) (sub_neg.2 hx.2)) hx_pos

private lemma strictMonoOn_logProxScalarObj_Ici_root {τ ε y : ℝ}
    (hε : 0 < ε) (hΔ : 0 < logProxDiscrim τ ε y) :
    StrictMonoOn (logProxScalarObj τ ε y) (Set.Ici (max 0 (logProxRoot τ ε y))) := by
  have ha0 : 0 ≤ max 0 (logProxRoot τ ε y) := le_max_left _ _
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    ((continuousOn_logProxScalarObj hε).mono (Ici_subset_Ici.2 ha0)) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx_pos : 0 < x + ε := by linarith [ha0, Set.mem_Ioi.1 hx]
  have hlt_roots : logProxLowerRoot τ ε y < logProxRoot τ ε y := by
    dsimp [logProxLowerRoot, logProxRoot]; linarith [Real.sqrt_pos.2 hΔ]
  have hgt_root : logProxRoot τ ε y < x := (le_max_right 0 _).trans_lt hx
  rw [(hasDerivAt_logProxScalarObj hx_pos.ne').deriv, logProxQuad_factor hΔ.le]
  exact div_pos (mul_pos (sub_pos.2 (hlt_roots.trans hgt_root)) (sub_pos.2 hgt_root)) hx_pos

private lemma hasDerivAt_logProxSymmObj_of_neg {τ ε y x : ℝ} (hx : x < 0) (hxε : -x + ε ≠ 0) :
    HasDerivAt (logProxSymmObj τ ε y) ((x - y) - τ / (-x + ε)) x := by
  have h1 := hasDerivAt_half_sub_sq y x
  have h2 : HasDerivAt (fun t : ℝ ↦ τ * Real.log (-t + ε)) (τ * ((-1 : ℝ) / (-x + ε))) x :=
    (((hasDerivAt_id x).neg.add_const ε).log hxε).const_mul τ
  have heq : (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - y) ^ 2 + τ * Real.log (-t + ε)) =ᶠ[𝓝 x]
      logProxSymmObj τ ε y := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with t ht
    rw [logProxSymmObj_def, abs_of_neg ht]
  exact ((h1.add h2).congr_of_eventuallyEq heq.symm).congr_deriv (by ring)

/-! #### 1. Universal Global Optimality and Monotonicity of `logGlobalProx` -/

/-- The global-comparison proximal map `logGlobalProx τ ε y` is always nonnegative. -/
theorem logGlobalProx_nonneg (τ ε y : ℝ) : 0 ≤ logGlobalProx τ ε y := by
  rw [logGlobalProx_def]; split_ifs with h; exacts [h.2.1.le, le_rfl]

/-- At `τ = 0`, `logGlobalProx 0 ε y = y` for all `ε > 0` and `y ≥ 0`. -/
@[simp]
theorem logGlobalProx_of_tau_zero {ε y : ℝ} (hε : 0 < ε) (hy : 0 ≤ y) :
    logGlobalProx 0 ε y = y := by
  have hΔ : logProxDiscrim 0 ε y = (y + ε) ^ 2 := by rw [logProxDiscrim_eq_sq_sub]; ring
  have hyε : 0 < y + ε := by linarith
  have hroot : logProxRoot 0 ε y = y := by
    rw [logProxRoot_def, logProxC1_def, hΔ, Real.sqrt_sq hyε.le]; ring
  rw [logGlobalProx_def, hΔ, hroot]
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp
  · refine ite_eq_left_iff.2 fun hnot ↦ False.elim (hnot ⟨sq_pos_of_pos hyε, hy_pos, ?_⟩)
    simp only [logProxScalarObj_def, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_mul, add_zero, zero_sub]
    positivity

/-- At `y = 0`, `logGlobalProx τ ε 0 = 0` for all `τ ≥ 0` and `ε > 0`. -/
theorem logGlobalProx_zero {τ ε : ℝ} (hτ : 0 ≤ τ) (hε : 0 < ε) :
    logGlobalProx τ ε 0 = 0 := by
  rw [logGlobalProx_def]
  refine ite_eq_right_iff.2 ?_
  rintro ⟨_, hroot_pos, hle⟩
  rw [logProxScalarObj_def, logProxScalarObj_def, zero_add, sub_self, sub_zero] at hle
  have hlog : τ * Real.log ε ≤ τ * Real.log (logProxRoot τ ε 0 + ε) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hε (by linarith)) hτ
  have hsq_pos : 0 < (1 / 2 : ℝ) * logProxRoot τ ε 0 ^ 2 := by positivity
  have hzero_sq : (1 / 2 : ℝ) * (0 : ℝ) ^ 2 = 0 := by ring
  linarith

/-- **Universal global optimality of `logGlobalProx`**: for all `τ ≥ 0`, `ε > 0`, `y ≥ 0`, and
`x ≥ 0`, `logGlobalProx τ ε y` globally minimizes `logProxScalarObj τ ε y` on `[0, ∞)`. -/
theorem logProxScalarObj_logGlobalProx_le {τ ε y x : ℝ}
    (hτ : 0 ≤ τ) (hε : 0 < ε) (hy : 0 ≤ y) (hx : 0 ≤ x) :
    logProxScalarObj τ ε y (logGlobalProx τ ε y) ≤ logProxScalarObj τ ε y x := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · rw [logGlobalProx_of_tau_zero hε hy, logProxScalarObj_def, logProxScalarObj_def]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, add_zero]
    positivity
  · by_cases hΔ : logProxDiscrim τ ε y ≤ 0
    · have h0 : logGlobalProx τ ε y = 0 := by
        rw [logGlobalProx_def]; exact ite_eq_right_iff.2 fun h ↦ False.elim (not_lt_of_ge hΔ h.1)
      rw [h0]
      exact (strictMonoOn_logProxScalarObj_of_discrim_nonpos hε hΔ).monotoneOn le_rfl hx hx
    · push Not at hΔ
      by_cases hroot : logProxRoot τ ε y ≤ 0
      · have h0 : logGlobalProx τ ε y = 0 := by
          rw [logGlobalProx_def]
          exact ite_eq_right_iff.2 fun h ↦ False.elim (not_lt_of_ge hroot h.2.1)
        rw [h0]
        have hmono := strictMonoOn_logProxScalarObj_Ici_root hε hΔ
        rw [max_eq_left hroot] at hmono
        exact hmono.monotoneOn le_rfl hx hx
      · push Not at hroot
        have hor : logProxScalarObj τ ε y 0 ≤ logProxScalarObj τ ε y x ∨
            logProxScalarObj τ ε y (logProxRoot τ ε y) ≤ logProxScalarObj τ ε y x := by
          by_cases hx1 : x ≤ max 0 (logProxLowerRoot τ ε y)
          · left
            rcases le_total (logProxLowerRoot τ ε y) 0 with hlow | hlow
            · rw [max_eq_left hlow] at hx1; rw [le_antisymm hx1 hx]
            · rw [max_eq_right hlow] at hx1
              exact (strictMonoOn_logProxScalarObj_Iic_lowerRoot hε hΔ).monotoneOn
                ⟨le_rfl, hlow⟩ ⟨hx, hx1⟩ hx
          · right; push Not at hx1
            by_cases hx2 : x ≤ logProxRoot τ ε y
            · have hlt_max : max 0 (logProxLowerRoot τ ε y) < logProxRoot τ ε y :=
                max_lt hroot
                  (by dsimp [logProxLowerRoot, logProxRoot]; linarith [Real.sqrt_pos.2 hΔ])
              exact (strictAntiOn_logProxScalarObj_between_roots hε hΔ).antitoneOn
                ⟨hx1.le, hx2⟩ ⟨hlt_max.le, le_rfl⟩ hx2
            · push Not at hx2
              have hmono := strictMonoOn_logProxScalarObj_Ici_root hε hΔ
              rw [max_eq_right hroot.le] at hmono
              exact hmono.monotoneOn le_rfl hx2.le hx2.le
        rw [logGlobalProx_def]
        split_ifs with hcmp
        · exact hor.elim (fun h0 ↦ hcmp.2.2.trans h0) id
        · have hgt : logProxScalarObj τ ε y 0 < logProxScalarObj τ ε y (logProxRoot τ ε y) := by
            by_contra! hle; exact hcmp ⟨hΔ, hroot, hle⟩
          exact hor.elim id (fun hr ↦ hgt.le.trans hr)

/-- **Monotonicity of `logGlobalProx`**: for `τ ≥ 0` and `ε > 0`, `y ↦ logGlobalProx τ ε y` is
nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_logGlobalProx {τ ε y₁ y₂ : ℝ}
    (hτ : 0 ≤ τ) (hε : 0 < ε) (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) :
    logGlobalProx τ ε y₁ ≤ logGlobalProx τ ε y₂ := by
  rcases eq_or_lt_of_le hy with rfl | hlt
  · exact le_rfl
  · set x₁ : ℝ := logGlobalProx τ ε y₁
    set x₂ : ℝ := logGlobalProx τ ε y₂
    have h₁ := logProxScalarObj_logGlobalProx_le hτ hε hy₁ (logGlobalProx_nonneg τ ε y₂)
    have h₂ := logProxScalarObj_logGlobalProx_le hτ hε (hy₁.trans hy) (logGlobalProx_nonneg τ ε y₁)
    change logProxScalarObj τ ε y₁ x₁ ≤ logProxScalarObj τ ε y₁ x₂ at h₁
    change logProxScalarObj τ ε y₂ x₂ ≤ logProxScalarObj τ ε y₂ x₁ at h₂
    rw [logProxScalarObj_def, logProxScalarObj_def] at h₁ h₂
    have hprod : (x₁ - x₂) * (y₂ - y₁) ≤ 0 := by linarith
    nlinarith [sub_pos.2 hlt]

/-! #### 2. Local Optimality and Monotonicity of `logStatThresh` when `τ = 0 ∨ ε ^ 2 ≤ τ` -/

/-- At `τ = 0`, `logStatThresh 0 ε y = y` for all `ε > 0` and `y ≥ 0`. -/
@[simp]
theorem logStatThresh_of_tau_zero {ε y : ℝ} (hε : 0 < ε) (hy : 0 ≤ y) :
    logStatThresh 0 ε y = y := by
  have hΔ : logProxDiscrim 0 ε y = (y + ε) ^ 2 := by rw [logProxDiscrim_eq_sq_sub]; ring
  have hyε : 0 < y + ε := by linarith
  rw [logStatThresh_def, hΔ,
    ite_eq_right_iff.2 (fun h ↦ False.elim (not_le_of_gt (sq_pos_of_pos hyε) h)),
    logProxRoot_def, logProxC1_def, hΔ, Real.sqrt_sq hyε.le]
  ring

private lemma logProxRoot_pos_of_le_tau_of_discrim_pos {τ ε y : ℝ}
    (hε : 0 < ε) (hy : 0 ≤ y) (hε2 : ε ^ 2 ≤ τ) (hΔ : 0 < logProxDiscrim τ ε y) :
    0 < logProxRoot τ ε y := by
  have hyε : 0 < y + ε := by linarith
  have hsq : (2 * ε) ^ 2 < (y + ε) ^ 2 := by rw [logProxDiscrim_eq_sq_sub] at hΔ; nlinarith
  have hc1 : 0 < logProxC1 y ε := by rw [logProxC1_def]; nlinarith
  rw [logProxRoot_def]; linarith [Real.sqrt_pos.2 hΔ]

/-- In the regime `τ = 0 ∨ ε ^ 2 ≤ τ`, `logStatThresh τ ε y` is nonnegative for `ε > 0`, `y ≥ 0`. -/
theorem logStatThresh_nonneg {τ ε y : ℝ}
    (hε : 0 < ε) (hreg : τ = 0 ∨ ε ^ 2 ≤ τ) (hy : 0 ≤ y) :
    0 ≤ logStatThresh τ ε y := by
  rcases hreg with rfl | hε2
  · rw [logStatThresh_of_tau_zero hε hy]; exact hy
  · rw [logStatThresh_def]
    split_ifs with hΔ
    · exact le_rfl
    · exact (logProxRoot_pos_of_le_tau_of_discrim_pos hε hy hε2 (lt_of_not_ge hΔ)).le

/-- In the regime `τ = 0 ∨ ε ^ 2 ≤ τ`, `logStatThresh τ ε 0 = 0` for all `ε > 0`. -/
theorem logStatThresh_zero {τ ε : ℝ} (hε : 0 < ε) (hreg : τ = 0 ∨ ε ^ 2 ≤ τ) :
    logStatThresh τ ε 0 = 0 := by
  rcases hreg with rfl | hε2
  · exact logStatThresh_of_tau_zero hε le_rfl
  · rw [logStatThresh_def]
    exact ite_eq_left_iff.2 fun hnot ↦
      False.elim (hnot (by rw [logProxDiscrim_eq_sq_sub]; nlinarith [sq_nonneg ε]))

/-- **Strict local optimality of `logStatThresh` on `[0, ∞)`** when `τ = 0 ∨ ε ^ 2 ≤ τ`. -/
theorem exists_pos_forall_lt_logProxScalarObj_logStatThresh {τ ε y : ℝ}
    (hε : 0 < ε) (hreg : τ = 0 ∨ ε ^ 2 ≤ τ) (hy : 0 ≤ y) :
    ∃ δ > (0 : ℝ), ∀ x : ℝ, 0 ≤ x → |x - logStatThresh τ ε y| < δ →
      x ≠ logStatThresh τ ε y →
      logProxScalarObj τ ε y (logStatThresh τ ε y) < logProxScalarObj τ ε y x := by
  rcases hreg with rfl | hε2
  · refine ⟨1, zero_lt_one, fun x _ _ hne ↦ ?_⟩
    rw [logStatThresh_of_tau_zero hε hy] at hne ⊢
    rw [logProxScalarObj_def, logProxScalarObj_def]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, add_zero]
    have hsub : x - y ≠ 0 := sub_ne_zero.2 hne
    positivity
  · by_cases hΔ : logProxDiscrim τ ε y ≤ 0
    · have h0 : logStatThresh τ ε y = 0 := by
        rw [logStatThresh_def]; exact ite_eq_left_iff.2 fun hnot ↦ False.elim (hnot hΔ)
      refine ⟨1, zero_lt_one, fun x hx _ hne ↦ ?_⟩
      rw [h0] at hne ⊢
      exact strictMonoOn_logProxScalarObj_of_discrim_nonpos hε hΔ le_rfl hx
        (lt_of_le_of_ne hx (Ne.symm hne))
    · push Not at hΔ
      have hroot : 0 < logProxRoot τ ε y := logProxRoot_pos_of_le_tau_of_discrim_pos hε hy hε2 hΔ
      have hstat : logStatThresh τ ε y = logProxRoot τ ε y := by
        rw [logStatThresh_def]; exact ite_eq_right_iff.2 fun h ↦ False.elim (not_le_of_gt hΔ h)
      let a : ℝ := max 0 (logProxLowerRoot τ ε y)
      have ha_lt : a < logProxRoot τ ε y :=
        max_lt hroot (by dsimp [logProxLowerRoot, logProxRoot]; linarith [Real.sqrt_pos.2 hΔ])
      refine ⟨logProxRoot τ ε y - a, sub_pos.2 ha_lt, fun x _ hdist hne ↦ ?_⟩
      rw [hstat] at hdist hne ⊢
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hax : a < x := by linarith [(abs_lt.1 hdist).1]
        exact strictAntiOn_logProxScalarObj_between_roots hε hΔ
          ⟨hax.le, hlt.le⟩ ⟨ha_lt.le, le_rfl⟩ hlt
      · have hmono := strictMonoOn_logProxScalarObj_Ici_root hε hΔ
        rw [max_eq_right hroot.le] at hmono
        exact hmono le_rfl hgt.le hgt

/-- In the regime `τ = 0 ∨ ε ^ 2 ≤ τ`, `logStatThresh τ ε y` locally minimizes
`logProxScalarObj τ ε y` on `Set.Ici 0`. -/
theorem isLocalMinOn_logStatThresh {τ ε y : ℝ}
    (hε : 0 < ε) (hreg : τ = 0 ∨ ε ^ 2 ≤ τ) (hy : 0 ≤ y) :
    IsLocalMinOn (logProxScalarObj τ ε y) (Set.Ici 0) (logStatThresh τ ε y) := by
  obtain ⟨δ, hδ, hstrict⟩ := exists_pos_forall_lt_logProxScalarObj_logStatThresh hε hreg hy
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (logStatThresh τ ε y) hδ] with x hx_ball hx0
  by_cases hxeq : x = logStatThresh τ ε y
  · rw [hxeq]
  · rw [Metric.mem_ball, Real.dist_eq] at hx_ball
    exact (hstrict x hx0 hx_ball hxeq).le

/-- In the regime `τ = 0 ∨ ε ^ 2 ≤ τ`, `logStatThresh τ ε y` locally minimizes
`logProxSymmObj τ ε y` on `ℝ`. -/
theorem isLocalMin_logProxSymmObj_logStatThresh {τ ε y : ℝ}
    (hε : 0 < ε) (hreg : τ = 0 ∨ ε ^ 2 ≤ τ) (hy : 0 ≤ y) :
    IsLocalMin (logProxSymmObj τ ε y) (logStatThresh τ ε y) := by
  obtain ⟨δ, hδ, hstrict⟩ := exists_pos_forall_lt_logProxScalarObj_logStatThresh hε hreg hy
  have hstat_nonneg : 0 ≤ logStatThresh τ ε y := logStatThresh_nonneg hε hreg hy
  have hsymm_eq : ∀ z : ℝ, 0 ≤ z → logProxSymmObj τ ε y z = logProxScalarObj τ ε y z :=
    fun z hz ↦ by rw [logProxSymmObj_def, logProxScalarObj_def, abs_of_nonneg hz]
  rcases eq_or_lt_of_le hstat_nonneg with h0 | hpos
  · rw [← h0] at hstrict ⊢
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with x hx_ball
    by_cases hx0 : x = 0
    · rw [hx0]
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx_ball
      have habs_lt : logProxScalarObj τ ε y 0 < logProxScalarObj τ ε y |x| :=
        hstrict |x| (abs_nonneg x) (by rwa [sub_zero, abs_abs]) (abs_ne_zero.2 hx0)
      have hsymm_le : logProxScalarObj τ ε y |x| ≤ logProxSymmObj τ ε y x := by
        rw [logProxScalarObj_def, logProxSymmObj_def]
        nlinarith [le_abs_self x, sq_abs x]
      rw [hsymm_eq 0 le_rfl]
      exact (habs_lt.trans_le hsymm_le).le
  · let r : ℝ := min δ (logStatThresh τ ε y)
    filter_upwards [Metric.ball_mem_nhds (logStatThresh τ ε y) (lt_min hδ hpos)] with x hx_ball
    rw [Metric.mem_ball, Real.dist_eq] at hx_ball
    have hx_nonneg : 0 ≤ x := by
      linarith [(abs_lt.1 (hx_ball.trans_le (min_le_right _ _))).1]
    rw [hsymm_eq _ hstat_nonneg, hsymm_eq x hx_nonneg]
    by_cases hxeq : x = logStatThresh τ ε y
    · rw [hxeq]
    · exact (hstrict x hx_nonneg (hx_ball.trans_le (min_le_left _ _)) hxeq).le

/-- **Monotonicity of `logStatThresh`** in the regime `τ = 0 ∨ ε ^ 2 ≤ τ`. -/
theorem monotoneOn_logStatThresh {τ ε y₁ y₂ : ℝ}
    (hε : 0 < ε) (hreg : τ = 0 ∨ ε ^ 2 ≤ τ) (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) :
    logStatThresh τ ε y₁ ≤ logStatThresh τ ε y₂ := by
  by_cases hΔ₁ : logProxDiscrim τ ε y₁ ≤ 0
  · rw [logStatThresh_def, ite_eq_left_iff.2 (fun hnot ↦ False.elim (hnot hΔ₁))]
    exact logStatThresh_nonneg hε hreg (hy₁.trans hy)
  · push Not at hΔ₁
    have hΔ_le : logProxDiscrim τ ε y₁ ≤ logProxDiscrim τ ε y₂ := by
      rw [logProxDiscrim_eq_sq_sub, logProxDiscrim_eq_sq_sub]
      have hpos : 0 < y₁ + ε := by linarith
      nlinarith
    have hΔ₂ : 0 < logProxDiscrim τ ε y₂ := hΔ₁.trans_le hΔ_le
    rw [logStatThresh_def, ite_eq_right_iff.2 (fun h ↦ False.elim (not_le_of_gt hΔ₁ h)),
      logStatThresh_def, ite_eq_right_iff.2 (fun h ↦ False.elim (not_le_of_gt hΔ₂ h)),
      logProxRoot_def, logProxRoot_def, logProxC1_def, logProxC1_def]
    linarith [Real.sqrt_le_sqrt hΔ_le]

/-- **Agreement of `logStatThresh` and `logGlobalProx`** when `τ = 0`, `y ≤ 2 * √τ - ε`, or
`τ / ε ≤ y`. -/
theorem logStatThresh_eq_logGlobalProx {τ ε y : ℝ}
    (hτ : 0 ≤ τ) (hε : 0 < ε) (hy : 0 ≤ y)
    (h : τ = 0 ∨ y ≤ 2 * Real.sqrt τ - ε ∨ τ / ε ≤ y) :
    logStatThresh τ ε y = logGlobalProx τ ε y := by
  rcases h with rfl | hsmall | hlarge
  · rw [logStatThresh_of_tau_zero hε hy, logGlobalProx_of_tau_zero hε hy]
  · have hΔ : logProxDiscrim τ ε y ≤ 0 := by
      rw [logProxDiscrim_eq_sq_sub]
      have hyε : 0 < y + ε := by linarith
      have hsq : (y + ε) ^ 2 ≤ (2 * Real.sqrt τ) ^ 2 :=
        pow_le_pow_left₀ hyε.le (by linarith) 2
      have h4 : (2 * Real.sqrt τ) ^ 2 = 4 * τ := by
        calc (2 * Real.sqrt τ) ^ 2 = 4 * Real.sqrt τ ^ 2 := by ring
          _ = 4 * τ := by rw [Real.sq_sqrt hτ]
      linarith
    rw [logStatThresh_def, ite_eq_left_iff.2 (fun hnot ↦ False.elim (hnot hΔ)),
      logGlobalProx_def, ite_eq_right_iff.2 (fun hc ↦ False.elim (not_lt_of_ge hΔ hc.1))]
  · by_cases hΔ : logProxDiscrim τ ε y ≤ 0
    · rw [logStatThresh_def, ite_eq_left_iff.2 (fun hnot ↦ False.elim (hnot hΔ)),
        logGlobalProx_def, ite_eq_right_iff.2 (fun hc ↦ False.elim (not_lt_of_ge hΔ hc.1))]
    · push Not at hΔ
      rw [logStatThresh_def, ite_eq_right_iff.2 (fun hc ↦ False.elim (not_le_of_gt hΔ hc))]
      have hτε : τ - ε * y ≤ 0 := by linarith [(div_le_iff₀ hε).1 hlarge]
      have hΔ_ge : (logProxC1 y ε) ^ 2 ≤ logProxDiscrim τ ε y := by
        rw [logProxDiscrim_def, logProxC1_def]; linarith
      have hroot_nonneg : 0 ≤ logProxRoot τ ε y := by
        have habs : |logProxC1 y ε| ≤ Real.sqrt (logProxDiscrim τ ε y) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hΔ_ge
        rw [logProxRoot_def]; linarith [neg_le_abs (logProxC1 y ε)]
      rcases eq_or_lt_of_le hroot_nonneg with hroot0 | hroot_pos
      · rw [← hroot0, logGlobalProx_def]
        exact (ite_eq_right_iff.2 fun hc ↦ False.elim ((ne_of_gt hc.2.1) hroot0.symm)).symm
      · have hlow_nonpos : logProxLowerRoot τ ε y ≤ 0 := by
          nlinarith [logProxLowerRoot_mul_logProxRoot hΔ.le]
        have hanti := strictAntiOn_logProxScalarObj_between_roots hε hΔ
        rw [max_eq_left hlow_nonpos] at hanti
        have hobj_lt : logProxScalarObj τ ε y (logProxRoot τ ε y) < logProxScalarObj τ ε y 0 :=
          hanti ⟨le_rfl, hroot_pos.le⟩ ⟨hroot_pos.le, le_rfl⟩ hroot_pos
        rw [logGlobalProx_def,
          ite_eq_left_iff.2 (fun hnot ↦ False.elim (hnot ⟨hΔ, hroot_pos, hobj_lt.le⟩))]

/-! #### 3. Phase-Transition and Experimental-Parameter Counterexamples -/

/-- At `(τ, ε, y) = (4, 1, 31 / 10)` inside `(3, 4)`, `logStatThresh 4 1 (31 / 10) = 3 / 2`. -/
theorem logStatThresh_four_one : logStatThresh 4 1 (31 / 10) = 3 / 2 := by
  have hΔ : logProxDiscrim 4 1 (31 / 10) = (9 / 10 : ℝ) ^ 2 := by
    rw [logProxDiscrim_def]; norm_num
  have hΔ_pos : 0 < logProxDiscrim 4 1 (31 / 10) := by rw [hΔ]; norm_num
  rw [logStatThresh_def, ite_eq_right_iff.2 (fun hc ↦ False.elim (not_le_of_gt hΔ_pos hc)),
    logProxRoot_def, logProxC1_def, hΔ, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)]
  norm_num

private lemma nine_tenths_lt_log_five_halves : (9 / 10 : ℝ) < Real.log (5 / 2) := by
  rw [show (5 / 2 : ℝ) = 5 / 2 from rfl, Real.log_div (by norm_num) (by norm_num)]
  linarith [(abs_sub_le_iff.1 Real.log_five_near_10).2, Real.log_two_lt_d9]

/-- Strict global suboptimality of `logStatThresh` at `(τ, ε, y) = (4, 1, 31 / 10)`. -/
theorem logProxScalarObj_zero_lt_logStatThresh_four_one :
    logProxScalarObj 4 1 (31 / 10) 0 = 961 / 200 ∧
      (961 / 200 : ℝ) < 976 / 200 ∧
      (976 / 200 : ℝ) < logProxScalarObj 4 1 (31 / 10) (logStatThresh 4 1 (31 / 10)) ∧
      logProxScalarObj 4 1 (31 / 10) 0 <
        logProxScalarObj 4 1 (31 / 10) (logStatThresh 4 1 (31 / 10)) := by
  have h0 : logProxScalarObj 4 1 (31 / 10) 0 = 961 / 200 := by
    rw [logProxScalarObj_def]
    simp only [zero_sub, zero_add, Real.log_one, mul_zero, add_zero]
    norm_num
  have hstat : (976 / 200 : ℝ) < logProxScalarObj 4 1 (31 / 10) (logStatThresh 4 1 (31 / 10)) := by
    rw [logStatThresh_four_one, logProxScalarObj_def, show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num]
    linarith [nine_tenths_lt_log_five_halves]
  exact ⟨h0, by norm_num, hstat, by linarith⟩

/-- At `(τ, ε, y) = (4, 1, 31 / 10)`, `logGlobalProx 4 1 (31 / 10) = 0`. -/
theorem logGlobalProx_four_one : logGlobalProx 4 1 (31 / 10) = 0 := by
  have hlt := logProxScalarObj_zero_lt_logStatThresh_four_one.2.2.2
  have hroot : logProxRoot 4 1 (31 / 10) = logStatThresh 4 1 (31 / 10) := by
    have hΔ : 0 < logProxDiscrim 4 1 (31 / 10) := by rw [logProxDiscrim_def]; norm_num
    rw [logStatThresh_def, ite_eq_right_iff.2 (fun hc ↦ False.elim (not_le_of_gt hΔ hc))]
  rw [logGlobalProx_def]
  exact ite_eq_right_iff.2 fun ⟨_, _, hle⟩ ↦ False.elim (by rw [hroot] at hle; linarith)

/-- **Experimental-parameter counterexample** at `(τ, ε, y) = (1 / 4, 10⁻⁸, 2)`. -/
theorem logProxScalarObj_zero_lt_logStatThresh_quarter_ten_inv_pow_eight :
    logProxScalarObj (1 / 4) ((10 : ℝ)⁻¹ ^ 8) 2 0 <
      logProxScalarObj (1 / 4) ((10 : ℝ)⁻¹ ^ 8) 2
        (logStatThresh (1 / 4) ((10 : ℝ)⁻¹ ^ 8) 2) := by
  set ε₀ : ℝ := (10 : ℝ)⁻¹ ^ 8
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; norm_num
  have hε₀_lt : ε₀ < 1 / 10 := by dsimp [ε₀]; norm_num
  have hΔ_gt : 1 < logProxDiscrim (1 / 4) ε₀ 2 := by rw [logProxDiscrim_eq_sq_sub]; nlinarith
  have hstat_eq : logStatThresh (1 / 4) ε₀ 2 = logProxRoot (1 / 4) ε₀ 2 := by
    rw [logStatThresh_def]; exact ite_eq_right_iff.2 fun hc ↦ False.elim (by linarith)
  have hroot_gt_one : 1 < logProxRoot (1 / 4) ε₀ 2 := by
    have hs : Real.sqrt 1 < Real.sqrt (logProxDiscrim (1 / 4) ε₀ 2) :=
      Real.sqrt_lt_sqrt zero_le_one hΔ_gt
    rw [Real.sqrt_one] at hs
    rw [logProxRoot_def, logProxC1_def]; linarith
  have hpos_rhs : 0 < logProxScalarObj (1 / 4) ε₀ 2 (logStatThresh (1 / 4) ε₀ 2) := by
    rw [hstat_eq, logProxScalarObj_def]
    have hlog_pos : 0 < Real.log (logProxRoot (1 / 4) ε₀ 2 + ε₀) := Real.log_pos (by linarith)
    nlinarith [sq_nonneg (logProxRoot (1 / 4) ε₀ 2 - 2)]
  have hexp8 : Real.exp 8 < (10 : ℝ) ^ 8 := by
    have h1 : Real.exp (8 : ℝ) = Real.exp 1 ^ 8 := by
      have hm := Real.exp_nat_mul 1 8
      rw [Nat.cast_ofNat, mul_one] at hm
      exact hm
    rw [h1]
    exact (pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide)).trans
      (by norm_num)
  have hlog_ε₀ : Real.log ε₀ < -8 := by
    rw [Real.log_lt_iff_lt_exp hε₀_pos, Real.exp_neg]
    have hinv : ε₀ = ((10 : ℝ) ^ 8)⁻¹ := by dsimp [ε₀]; rw [inv_pow]
    rw [hinv]; exact inv_strictAnti₀ (Real.exp_pos 8) hexp8
  have hneg_lhs : logProxScalarObj (1 / 4) ε₀ 2 0 < 0 := by
    rw [logProxScalarObj_def, zero_add]
    have hq : (1 / 2 : ℝ) * ((0 : ℝ) - 2) ^ 2 = 2 := by norm_num
    have hmul : (1 / 4 : ℝ) * Real.log ε₀ < (1 / 4 : ℝ) * (-8) :=
      mul_lt_mul_of_pos_left hlog_ε₀ (by norm_num)
    have hval : (1 / 4 : ℝ) * (-8) = -2 := by norm_num
    linarith
  exact hneg_lhs.trans hpos_rhs

/-! #### 4. Negative-Output and Non-Stationarity Counterexamples when `0 < τ < ε ^ 2` -/

/-- At `(τ, ε, y) = (1, 2, 1 / 6)` (with `0 < τ < ε ^ 2`),
`logProxDiscrim 1 2 (1 / 6) = 25 / 36`. -/
theorem logProxDiscrim_one_two : logProxDiscrim 1 2 (1 / 6) = 25 / 36 := by
  rw [logProxDiscrim_def]; norm_num

/-- At `(τ, ε, y) = (1, 2, 1 / 6)`, `logStatThresh 1 2 (1 / 6) = -1 / 2 < 0`. -/
theorem logStatThresh_one_two : logStatThresh 1 2 (1 / 6) = -1 / 2 := by
  have hΔ : logProxDiscrim 1 2 (1 / 6) = (5 / 6 : ℝ) ^ 2 := by
    rw [logProxDiscrim_one_two]; norm_num
  have hΔ_pos : 0 < logProxDiscrim 1 2 (1 / 6) := by rw [hΔ]; norm_num
  rw [logStatThresh_def, ite_eq_right_iff.2 (fun hc ↦ False.elim (not_le_of_gt hΔ_pos hc)),
    logProxRoot_def, logProxC1_def, hΔ, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 6)]
  norm_num

/-- At `(τ, ε, y) = (1, 2, 1 / 6)`, `deriv (logProxSymmObj 1 2 (1 / 6)) (-1 / 2) = -16 / 15`. -/
theorem deriv_logProxSymmObj_one_two :
    deriv (logProxSymmObj 1 2 (1 / 6)) (-1 / 2) = -16 / 15 := by
  rw [(hasDerivAt_logProxSymmObj_of_neg (by norm_num : (-1 / 2 : ℝ) < 0) (by norm_num)).deriv]
  norm_num

/-- At `(τ, ε, y) = (1, 2, 1 / 6)`, `deriv (logProxScalarObj 1 2 (1 / 6)) (1 / 2) = 11 / 15`. -/
theorem deriv_logProxScalarObj_one_two :
    deriv (logProxScalarObj 1 2 (1 / 6)) (1 / 2) = 11 / 15 := by
  rw [(hasDerivAt_logProxScalarObj (by norm_num : (1 / 2 : ℝ) + 2 ≠ 0)).deriv]
  dsimp [logProxQuad, logProxC1]; norm_num

/-- **Sharpness of `ε ^ 2 ≤ τ`**: whenever `0 < τ < ε ^ 2`, there exists `y > 0` with
`0 < logProxDiscrim τ ε y`, `logStatThresh τ ε y < 0`, and
`deriv (logProxSymmObj τ ε y) (logStatThresh τ ε y) < 0`. -/
theorem exists_pos_logStatThresh_neg_of_lt_sq {τ ε : ℝ}
    (hτ : 0 < τ) (hε : 0 < ε) (hlt : τ < ε ^ 2) :
    ∃ y > (0 : ℝ), 0 < logProxDiscrim τ ε y ∧ logStatThresh τ ε y < 0 ∧
      deriv (logProxSymmObj τ ε y) (logStatThresh τ ε y) < 0 := by
  let a : ℝ := max 0 (2 * Real.sqrt τ - ε)
  let b : ℝ := τ / ε
  have hsqrt_lt : Real.sqrt τ < ε := Real.sqrt_sq hε.le ▸ Real.sqrt_lt_sqrt hτ.le hlt
  have hsq_tau : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have hab : a < b := max_lt (div_pos hτ hε) (by
    rw [lt_div_iff₀ hε]; nlinarith [sq_pos_of_pos (sub_pos.2 hsqrt_lt)])
  let y : ℝ := (a + b) / 2
  have hay : a < y := by dsimp [y]; linarith
  have hyb : y < b := by dsimp [y]; linarith
  have hy_pos : 0 < y := lt_of_le_of_lt (le_max_left _ _) hay
  have hΔ_pos : 0 < logProxDiscrim τ ε y := by
    rw [logProxDiscrim_eq_sq_sub]
    have hgt : 2 * Real.sqrt τ < y + ε := by linarith [lt_of_le_of_lt (le_max_right _ _) hay]
    have hsq_lt : (2 * Real.sqrt τ) ^ 2 < (y + ε) ^ 2 :=
      sq_lt_sq₀ (by positivity) (by positivity) |>.2 hgt
    nlinarith
  have hy_lt_ε : y < ε := hyb.trans (by dsimp [b]; rw [div_lt_iff₀ hε]; nlinarith)
  have hτε_pos : 0 < τ - ε * y := by linarith [(lt_div_iff₀ hε).1 hyb]
  have hstat_neg : logStatThresh τ ε y < 0 := by
    rw [logStatThresh_def, ite_eq_right_iff.2 (fun hc ↦ False.elim (not_le_of_gt hΔ_pos hc)),
      logProxRoot_def, logProxC1_def]
    have hΔ_lt : logProxDiscrim τ ε y < (ε - y) ^ 2 := by rw [logProxDiscrim_def]; nlinarith
    have hsqrt_bound : Real.sqrt (logProxDiscrim τ ε y) < ε - y :=
      Real.sqrt_sq (sub_pos.2 hy_lt_ε).le ▸ Real.sqrt_lt_sqrt hΔ_pos.le hΔ_lt
    linarith
  have hderiv_neg : deriv (logProxSymmObj τ ε y) (logStatThresh τ ε y) < 0 := by
    set s : ℝ := logStatThresh τ ε y
    have hs_ε : 0 < -s + ε := by linarith
    rw [(hasDerivAt_logProxSymmObj_of_neg hstat_neg hs_ε.ne').deriv]
    linarith [div_pos hτ hs_ε]
  exact ⟨y, hy_pos, hΔ_pos, hstat_neg, hderiv_neg⟩

/-! #### 5. Universal Coercive Linear Growth Bounds -/

/-- **Universal coercive linear growth bound for `logStatThresh`**. -/
theorem le_two_mul_abs_logStatThresh_add {τ ε y : ℝ}
    (hτ : 0 ≤ τ) (hε : 0 < ε) (hy : 0 ≤ y) :
    y ≤ 2 * |logStatThresh τ ε y| + max (2 * Real.sqrt τ) (τ / ε) + ε := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · rw [logStatThresh_of_tau_zero hε hy, abs_of_nonneg hy, Real.sqrt_zero, mul_zero, zero_div,
      max_self]
    linarith
  · by_cases hΔ : logProxDiscrim τ ε y ≤ 0
    · rw [logProxDiscrim_eq_sq_sub] at hΔ
      have h4 : (2 * Real.sqrt τ) ^ 2 = 4 * τ := by
        calc (2 * Real.sqrt τ) ^ 2 = 4 * Real.sqrt τ ^ 2 := by ring
          _ = 4 * τ := by rw [Real.sq_sqrt hτ_pos.le]
      have hyε_le : y + ε ≤ 2 * Real.sqrt τ := by
        have h0 : 0 ≤ 2 * Real.sqrt τ := by positivity
        nlinarith [sq_nonneg (y + ε - 2 * Real.sqrt τ)]
      linarith [le_max_left (2 * Real.sqrt τ) (τ / ε), abs_nonneg (logStatThresh τ ε y)]
    · push Not at hΔ
      have hstat : logStatThresh τ ε y = logProxRoot τ ε y := by
        rw [logStatThresh_def]; exact ite_eq_right_iff.2 fun hc ↦ False.elim (not_le_of_gt hΔ hc)
      have h2 : y - ε ≤ 2 * logStatThresh τ ε y := by
        rw [hstat, logProxRoot_def, logProxC1_def]
        linarith [Real.sqrt_nonneg (logProxDiscrim τ ε y)]
      have hmax : 0 ≤ max (2 * Real.sqrt τ) (τ / ε) :=
        le_trans (by positivity) (le_max_left _ _)
      linarith [le_abs_self (logStatThresh τ ε y)]

/-- **Universal coercive linear growth bound for `logGlobalProx`**. -/
theorem le_two_mul_logGlobalProx_add {τ ε y : ℝ}
    (hτ : 0 ≤ τ) (hε : 0 < ε) (hy : 0 ≤ y) :
    y ≤ 2 * logGlobalProx τ ε y + max (2 * Real.sqrt τ) (τ / ε) + ε := by
  by_cases hle : y ≤ max (2 * Real.sqrt τ) (τ / ε)
  · linarith [logGlobalProx_nonneg τ ε y]
  · push Not at hle
    have hgt_sqrt : 2 * Real.sqrt τ < y := (le_max_left _ _).trans_lt hle
    have hgt_div : τ / ε < y := (le_max_right _ _).trans_lt hle
    have heq := logStatThresh_eq_logGlobalProx hτ hε hy (Or.inr (Or.inr hgt_div.le))
    have hΔ_pos : 0 < logProxDiscrim τ ε y := by
      rw [logProxDiscrim_eq_sq_sub]
      have h0 : 0 ≤ 2 * Real.sqrt τ := by positivity
      have hyε : 2 * Real.sqrt τ < y + ε := by linarith
      have h4 : (2 * Real.sqrt τ) ^ 2 = 4 * τ := by
        calc (2 * Real.sqrt τ) ^ 2 = 4 * Real.sqrt τ ^ 2 := by ring
          _ = 4 * τ := by rw [Real.sq_sqrt hτ]
      nlinarith
    have hprox_eq : logGlobalProx τ ε y = logProxRoot τ ε y := by
      rw [← heq, logStatThresh_def]
      exact ite_eq_right_iff.2 fun hc ↦ False.elim (not_le_of_gt hΔ_pos hc)
    have h2 : y - ε ≤ 2 * logGlobalProx τ ε y := by
      rw [hprox_eq, logProxRoot_def, logProxC1_def]
      linarith [Real.sqrt_nonneg (logProxDiscrim τ ε y)]
    have hmax : 0 ≤ max (2 * Real.sqrt τ) (τ / ε) :=
      le_trans (by positivity) (le_max_left _ _)
    linarith

end TubalTensor

end
